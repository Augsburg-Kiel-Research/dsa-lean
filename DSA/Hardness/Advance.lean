/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ScanRound

@[expose] public section

/-!
# Updating the lists after a complete round

For an even index, take the three addresses found in its red test.
For an odd index, take the three addresses found in its blue test.
An outside child of a successful red test can serve as a barrier
even if that red index itself is trimmed.
-/

namespace DSA.Hardness.Spacing.TwoPhases
open Finset Trimming

variable {K D a N : ℕ} {s : Line (K+D) (21*a)} {t : Line (K+D) (7*a)}
    (R : TwoPhases K D a s t) (d : s.Mark N)

structure Retained (A : Finset ℕ) (x y z : ℕ → ℕ) : Prop where
  odd : N%2 = 1
  sub : A ⊆ d.kept
  rwnd : ∀ i ∈ A, i%2 = 0 → R.red.Window (d.redLo i) (d.redHi i) (d.x i)
  bwnd : ∀ i ∈ A, i%2 = 1 → R.blue.Window (z (i-1)+7*a) (x (i+1)) (d.x i)
  red : ∀ i ∈ A, i%2 = 0 →
    R.red.Block (d.redLo i) (d.redHi i) (x i) (y i) (z i)
  blue : ∀ i ∈ A, i%2 = 1 →
    R.blue.Block (z (i-1)+7*a) (x (i+1)) (x i) (y i) (z i)

def weave (x x' : ℕ → ℕ) (i : ℕ) := if i%2 = 0 then x i else x' i

theorem retain {fr fb : Finset ℕ} {r b v r' b' v' : ℕ → ℕ}
    (hN : N%2 = 1) (hr : R.redOK d fr r b v) (hb : R.blueOK d fr fb r v r' b' v') :
    R.Retained d (keep d.kept {0} {N-1} fr fb) (weave r r') (weave b b') (weave v v') := by
  let A := keep d.kept {0} {N-1} fr fb
  have even (i : ℕ) (hi : i ∈ A) (he : i%2 = 0) : i ∈ redTests d.kept N \ fr := by
    rcases (mem_keep hi).2 with h | h
    · exact h
    · have := (mem_blueTests d.limit hN (mem_sdiff.mp h).1).2.1
      omega
  have odd (i : ℕ) (hi : i ∈ A) (ho : i%2 = 1) : i ∈ blueTests d.kept N fr \ fb := by
    rcases (mem_keep hi).2 with h | h
    · have := (mem_redTests (mem_sdiff.mp h).1).2.1
      omega
    · exact h
  refine ⟨hN,fun _ h => (mem_keep h).1,?_,?_,?_,?_⟩
  · intro i hi he
    exact d.red_window R.red R.red_start R.red_walls hN i (mem_sdiff.mp (even i hi he)).1
  · intro i hi ho
    simp only [weave, show (i-1)%2 = 0 by omega, show (i+1)%2 = 0 by omega, ite_true]
    exact R.neighbor_window d hN hr i (mem_sdiff.mp (odd i hi ho)).1
  · intro i hi he
    simp only [weave,he,ite_true]
    exact hr i (even i hi he)
  · intro i hi ho
    simp only [weave, show i%2 ≠ 0 by omega, show (i-1)%2 = 0 by omega,
      show (i+1)%2 = 0 by omega, ite_true, ite_false]
    exact hb i (odd i hi ho)

namespace Retained
variable {R d} {A : Finset ℕ} {x y z : ℕ → ℕ} (a₀ : R.Retained d A x y z)
include a₀

theorem mem (i : ℕ) (hi : i ∈ A) : x i ∈ t.all ∧ y i ∈ t.all ∧ z i ∈ t.all := by
  by_cases he : i%2 = 0
  · obtain ⟨hx,hy,hz⟩ := R.red_colors (a₀.red i hi he)
    exact ⟨mem_union_left _ hx,mem_union_right _ hy,mem_union_left _ hz⟩
  · obtain ⟨hx,hy,hz⟩ := R.blue_colors (a₀.blue i hi (by omega))
    exact ⟨mem_union_right _ hx,mem_union_left _ hy,mem_union_right _ hz⟩

theorem apart (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ A) (hne : i ≠ j) :
    Disjoint ({x i,y i,z i} : Finset ℕ) {x j,y j,z j} := by
  have ne : d.x i ≠ d.x j := fun e => hne (d.inj (a₀.sub hi) (a₀.sub hj) e)
  by_cases he : i%2 = 0 <;> by_cases he' : j%2 = 0
  · exact (a₀.red i hi he).disjoint (a₀.red j hj he')
      ((a₀.rwnd i hi he).disjoint (a₀.rwnd j hj he') ne)
  · exact R.distinct (a₀.red i hi he) (a₀.blue j hj (by omega))
  · exact (R.distinct (a₀.red j hj he') (a₀.blue i hi (by omega))).symm
  · have ho : i%2 = 1 := by omega
    have ho' : j%2 = 1 := by omega
    exact (a₀.blue i hi ho).disjoint (a₀.blue j hj ho')
      ((a₀.bwnd i hi ho).disjoint (a₀.bwnd j hj ho') ne)

theorem across (i : ℕ) (hi : i ∈ A) (hj : i+1 ∈ A) : t.Next (z i) (x (i+1)) := by
  have hx := (a₀.mem i hi).2.2
  have hy := (a₀.mem _ hj).1
  by_cases he : i%2 = 0
  · have h := a₀.blue _ hj (by omega)
    rw [Nat.add_sub_cancel] at h
    exact Line.tight hx hy h.low (by have := h.gaps.1; omega)
  · have h := a₀.blue i hi (by omega)
    exact Line.tight hx hy h.high (by have := h.gaps.2.2.2; omega)

theorem expand : ∃ d' : t.Mark (3*N), d'.kept = children A := by
  refine t.expand A x y z (Subset.trans a₀.sub d.limit) a₀.odd ?_
    (fun i hi he => R.red_colors (a₀.red i hi he))
    (fun i hi ho => R.blue_colors (a₀.blue i hi ho)) a₀.apart a₀.across ?_ ?_
  · intro i hi
    obtain ⟨hx,hy,hz⟩ := a₀.mem i hi
    by_cases he : i%2 = 0
    · exact (a₀.red i hi he).next hx hy hz
    · exact (a₀.blue i hi (by omega)).next hx hy hz
  · intro hi p hp
    have hg := (a₀.red 0 hi rfl).gaps.1
    rw [show d.redLo 0 = 0 by simp [Line.Mark.redLo]] at hg
    by_contra! h
    rcases t.apart p hp _ (a₀.mem 0 hi).1 h.ne with h | h <;> omega
  · intro hi p hp
    have := a₀.odd
    have hg := (a₀.red _ hi (by omega)).gaps.2.2.2
    rw [show d.redHi (N-1) = K+D by simp [Line.Mark.redHi]] at hg
    have := t.top p hp
    by_contra! h
    rcases t.apart _ (a₀.mem _ hi).2.2 p hp h.ne with h | h <;> omega

end Retained

include R in
/-- Each pair of phases gives the next proof lists and the two
five-snapshot scans with the stated simultaneous loss bounds. -/
theorem advance (hN : N%2 = 1) :
    ∃ (d' : t.Mark (3*N)) (red blue : Scan K D 5),
      let fr := (red.failed a).card
      let fb := (blue.failed a).card
      let e := ends d.kept {0} {N-1}
      3*N-d'.kept.card ≤ 3*(N-d.kept.card + 2*e + 3*fr + fb) ∧
      ends d'.kept {0} {3*N-1} ≤ e + 2*fr + 2*fb := by
  obtain ⟨r,b,_,_,_,_,_,_,hr,hb⟩ := R.tests d hN
  obtain ⟨d',hd⟩ := (R.retain d hN hr hb).expand
  refine ⟨d',r,b,?_⟩
  have hl : protectLeft {0} = {0} := by simp [protectLeft]
  have hu : protectRight {N-1} = {3*N-1} := by
    simp only [protectRight,image_singleton]
    congr 1
    omega
  have step := expand_step N d.kept {0} {N-1} (r.failed a) (b.failed a)
  rw [hl,hu] at step
  rw [hd]
  exact step

end DSA.Hardness.Spacing.TwoPhases
