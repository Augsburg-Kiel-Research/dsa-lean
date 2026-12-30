/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.PhaseCells
public import DSA.Hardness.TwoPhases
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Reading a complete round from a timed prefix

The terminal requests of a uniform prefix give a line of equal heights.
Their addresses are distinct because they are active simultaneously.
The two phases use this line and the terminal line of the extension.
Their common snapshot contains the three surviving children of each red
parent and the unchanged blue parents.
-/

namespace DSA.Hardness.Prefix
open Finset Spacing
open Spacing.Division.Kind

variable {J : Type} [Fintype J] (P : Prefix J) {y : J → ℕ} {w H : ℕ}

def side (y : J → ℕ) (r : Bool) : Finset ℕ :=
  (univ.filter (fun j : P.Last => P.red j.val = r)).image (fun j => y j.val)

@[simp] theorem mem_side {x : ℕ} {r : Bool} :
    x ∈ P.side y r ↔ ∃ j : P.Last, P.red j.val = r ∧ y j.val = x := by
  simp [side]

theorem mem_sides {x : ℕ} :
    x ∈ P.side y true ∪ P.side y false ↔ ∃ j : P.Last, y j.val = x := by
  rw [mem_union, mem_side, mem_side]
  constructor
  · rintro (⟨j,_,e⟩ | ⟨j,_,e⟩) <;> exact ⟨j,e⟩
  · rintro ⟨j,e⟩
    cases h : P.red j.val
    · exact .inr ⟨j,h,e⟩
    · exact .inl ⟨j,h,e⟩

omit [Fintype J] in
theorem last_injective (hp : P.Packed y H) :
    Function.Injective (fun j : P.Last => y j.val) := by
  intro i j h
  change y i.val = y j.val at h
  apply Subtype.ext
  by_contra hn
  have := P.pos i.val
  have := P.pos j.val
  rcases hp.apart (P.parent_alive i) (P.parent_alive j) hn with he | he <;> omega

/-- The addresses of all terminal requests, separated by color. -/
def line (hw : 0 < w) (hu : P.Uniform w) (hp : P.Packed y H) : Spacing.Line H w where
  red := P.side y true
  blue := P.side y false
  pos := hw
  colors := by
    refine disjoint_left.mpr ?_
    intro x h₁ h₂
    obtain ⟨i,hi,ei⟩ := P.mem_side.mp h₁
    obtain ⟨j,hj,ej⟩ := P.mem_side.mp h₂
    have e : i = j := P.last_injective hp (ei.trans ej.symm)
    rw [e, hj] at hi
    contradiction
  top := by
    intro x hx
    obtain ⟨i,rfl⟩ := P.mem_sides.mp hx
    rw [← hu i]
    exact hp.top_nat _
  apart := by
    intro x hx z hz hne
    obtain ⟨i,rfl⟩ := P.mem_sides.mp hx
    obtain ⟨j,rfl⟩ := P.mem_sides.mp hz
    have h := hp.apart (P.parent_alive i) (P.parent_alive j) (fun e => hne (congrArg y e))
    rw [hu i, hu j] at h
    exact h

theorem line_image (hw : 0 < w) (hu : P.Uniform w) (hp : P.Packed y H) :
    (P.input.live P.T).image y = (P.line hw hu hp).all := by
  ext x
  rw [mem_image, Line.all]
  change (∃ i ∈ P.input.live P.T, y i = x) ↔ x ∈ P.side y true ∪ P.side y false
  simp only [Instance.mem_live, active_iff, terminal_iff, mem_sides]
  constructor
  · rintro ⟨i,hi,e⟩
    exact ⟨⟨i,hi⟩,e⟩
  · rintro ⟨j,e⟩
    exact ⟨j.val,j.property,e⟩

theorem line_card (hw : 0 < w) (hu : P.Uniform w) (hp : P.Packed y H) :
    (P.line hw hu hp).all.card = Fintype.card P.Last := by
  have eq : (P.line hw hu hp).all = univ.image (fun i : P.Last => y i.val) := by
    ext x
    exact (P.mem_sides).trans (by simp)
  rw [eq, card_image_of_injective _ (P.last_injective hp), card_univ]

/-- At the end, each pair of outer children has its parent's color,
and each middle child has the opposite color. -/
theorem next_side {a : ℕ} (ha : 0 < a) (z : P.Next → ℕ) (r : Bool) :
    (P.extend ha).side z r = P.rows z r first ∪ P.rows z r second ∪ P.rows z (!r) last := by
  ext x
  simp only [mem_side, mem_union, mem_rows]
  constructor
  · rintro ⟨u,hr,he⟩
    obtain ⟨⟨j,i⟩,rfl⟩ := (P.lastEquiv ha).symm.surjective u
    change (P.extend ha).red (P.child ha j i).val = r at hr
    change z (P.child ha j i).val = x at he
    rw [P.child_red] at hr
    rw [← P.stage_child] at he
    fin_cases i
    · exact .inl (.inl ⟨j,hr,he⟩)
    · have h : (!P.red j.val) = r := hr
      exact .inr ⟨j,by simp [← h],he⟩
    · exact .inl (.inr ⟨j,hr,he⟩)
  · rintro ((⟨j,hr,he⟩ | ⟨j,hr,he⟩) | ⟨j,hr,he⟩)
    · exact ⟨P.child ha j 0,hr,he⟩
    · exact ⟨P.child ha j 2,hr,he⟩
    · refine ⟨P.child ha j 1,?_,he⟩
      change (!P.red j.val) = r
      simp [hr]

/-- Assemble the two snapshots of the terminal lines and the actual
occupied cells at all times in both phases. -/
def roundData {a K D : ℕ} {ha : 0 < a} {z : P.Next → ℕ} (hu : P.Uniform (21*a))
    (hp : (P.extend ha).Packed z (K+D))
    (full : ∀ t : ℕ, t ≤ P.T+8 → (P.extend ha).input.load t = K) :
    Spacing.TwoPhases K D a (P.line (by omega) hu hp.restrict)
      ((P.extend ha).line (by omega) (P.next_uniform ha) hp) where
  red := P.phaseCells hu hp true
  blue := P.phaseCells hu hp false
  red_start := rfl
  red_walls := P.walls_true z
  blue_start := rfl
  blue_walls := P.walls_false z
  red_end := P.next_side ha z true
  blue_end := P.next_side ha z false
  red_inside j := hp.occupied_subset (P.phaseStart true + j.val)
  red_full j := hp.occupied_card (full (P.phaseStart true + j.val) (by simp [phaseStart]; omega))
  blue_inside j := hp.occupied_subset (P.phaseStart false + j.val)
  blue_full j := hp.occupied_card (full (P.phaseStart false + j.val) (by simp [phaseStart]; omega))

end DSA.Hardness.Prefix
