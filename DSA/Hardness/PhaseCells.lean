/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Phase
public import DSA.Hardness.Window
public import DSA.Hardness.Occupancy

@[expose] public section

/-!
# Reading a division phase from a timed packing

A row records the addresses of one batch of the current color. In the
red phase the stationary blue requests are parents. In the blue phase
the stationary red requests are the three surviving children per parent.
-/

namespace DSA.Hardness.Prefix
open Finset Spacing
open Spacing.Division (Kind live size)
open Spacing.Division.Kind

variable {J : Type} [Fintype J] (P : Prefix J) {a H : ℕ}

def rows (y : P.Next → ℕ) (r : Bool) (k : Kind) : Finset ℕ :=
  (univ.filter (fun j : P.Last => P.red j.val = r)).image (fun j => y (P.stage j k))

def walls (y : P.Next → ℕ) (r : Bool) : Finset ℕ :=
  (live (if r then 0 else 4)).biUnion (P.rows y (!r))

def barrier (r : Bool) (a : ℕ) := if r then 21*a else 7*a

@[simp] theorem mem_rows {y : P.Next → ℕ} {r : Bool} {k : Kind} {x : ℕ} :
    x ∈ P.rows y r k ↔ ∃ j : P.Last, P.red j.val = r ∧ y (P.stage j k) = x := by
  simp [rows]

@[simp] theorem walls_true (y : P.Next → ℕ) :
    P.walls y true = P.rows y false parent := by
  simp [walls, live]

@[simp] theorem walls_false (y : P.Next → ℕ) :
    P.walls y false =
      P.rows y true first ∪ P.rows y true second ∪ P.rows y true last := by
  simp [walls, live, union_assoc]

theorem mem_walls {y : P.Next → ℕ} {r : Bool} {x : ℕ} :
    x ∈ P.walls y r ↔ ∃ j : P.Last, P.red j.val ≠ r ∧
      ∃ k ∈ live (if r then 0 else 4), y (P.stage j k) = x := by
  unfold walls
  rw [mem_biUnion]
  constructor
  · rintro ⟨k,hk,hx⟩
    obtain ⟨j,hj,e⟩ := P.mem_rows.mp hx
    exact ⟨j, by rw [hj]; cases r <;> decide, k, hk, e⟩
  · rintro ⟨j,hj,k,hk,e⟩
    refine ⟨k,hk,P.mem_rows.mpr ⟨j,?_,e⟩⟩
    cases r <;> simpa using hj

private theorem wall_size {r : Bool} {k : Kind}
    (hk : k ∈ live (if r then 0 else 4)) : size k * a = barrier r a := by
  cases r
  · simp [live] at hk
    rcases hk with rfl | rfl | rfl <;> rfl
  · simp [live] at hk
    subst k
    rfl

private theorem seen (k : Kind) : ∃ z, k ∈ live z := by cases k <;> decide

/-- All occupied cells at the five snapshots come from the live rows
or from the stationary barriers of the opposite color. -/
def phaseCells {ha : 0 < a} {y : P.Next → ℕ} (hu : P.Uniform (21*a))
    (hp : (P.extend ha).Packed y H) (r : Bool) : Spacing.Phase H a (barrier r a) where
  rows := P.rows y r
  walls := P.walls y r
  occ z := (P.extend ha).occupied y (P.phaseStart r + z.val)
  pos := ha
  thick := by unfold barrier; split <;> omega
  top := by
    intro k x hx
    obtain ⟨j,_,rfl⟩ := P.mem_rows.mp hx
    rw [← P.stage_height ha hu j k]
    exact hp.top_nat _
  clear := by
    intro k x hx b hb
    obtain ⟨j,hj,rfl⟩ := P.mem_rows.mp hx
    obtain ⟨i,hi,m,hm,rfl⟩ := P.mem_walls.mp hb
    obtain ⟨z,hk⟩ := seen k
    have aj := (P.phase_active ha r z _).mpr (Or.inl ⟨j,hj,k,hk,rfl⟩)
    have ai := (P.phase_active ha r z _).mpr (Or.inr ⟨i,hi,m,hm,rfl⟩)
    have ne : P.stage j k ≠ P.stage i m := by
      intro e
      exact hi ((P.stage_inj.mp e).1 ▸ hj)
    have h := hp.apart aj ai ne
    rw [P.stage_height ha hu, P.stage_height ha hu, wall_size hm] at h
    exact h
  apart := by
    intro z k hk m hm x hx b hb hne
    obtain ⟨j,hj,rfl⟩ := P.mem_rows.mp hx
    obtain ⟨i,hi,rfl⟩ := P.mem_rows.mp hb
    have aj := (P.phase_active ha r z _).mpr (Or.inl ⟨j,hj,k,hk,rfl⟩)
    have ai := (P.phase_active ha r z _).mpr (Or.inl ⟨i,hi,m,hm,rfl⟩)
    have ne : P.stage j k ≠ P.stage i m := fun e =>
      hne.elim (fun h => h (P.stage_inj.mp e).2) (fun h => h (congrArg y e))
    have h := hp.apart aj ai ne
    rw [P.stage_height ha hu, P.stage_height ha hu] at h
    exact h
  cover := by
    intro z c hc
    obtain ⟨u,ht,lo,hi⟩ := mem_occupied.mp hc
    apply mem_union.mpr
    rcases (P.phase_active ha r z u).mp ht with ⟨j,hj,k,hk,rfl⟩ | ⟨j,hj,k,hk,rfl⟩
    · rw [P.stage_height ha hu] at hi
      have hr : y (P.stage j k) ∈ P.rows y r k := P.mem_rows.mpr ⟨j,hj,rfl⟩
      exact .inl (mem_biUnion.mpr ⟨k,hk,
        mem_biUnion.mpr ⟨_,hr,mem_Ico.mpr ⟨lo,hi⟩⟩⟩)
    · rw [P.stage_height ha hu, wall_size hk] at hi
      have hw : y (P.stage j k) ∈ P.walls y r := P.mem_walls.mpr ⟨j,hj,k,hk,rfl⟩
      exact .inr (mem_biUnion.mpr ⟨_,hw,mem_Ico.mpr ⟨lo,hi⟩⟩)

end DSA.Hardness.Prefix
