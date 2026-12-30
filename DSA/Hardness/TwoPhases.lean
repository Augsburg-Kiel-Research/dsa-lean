/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Block

@[expose] public section

namespace DSA.Hardness.Spacing
open Finset Division
open Division.Kind

/-- Two consecutive phases of a single round. The surviving children
of the red phase are precisely the barriers of the blue phase. -/
structure TwoPhases (K D a : ℕ) (s : Line (K+D) (21*a)) (t : Line (K+D) (7*a)) where
  red : Phase (K+D) a (21*a)
  blue : Phase (K+D) a (7*a)
  red_start : red.rows parent = s.red
  red_walls : red.walls = s.blue
  blue_start : blue.rows parent = s.blue
  blue_walls : blue.walls = red.outer ∪ red.rows last
  red_end : t.red = red.outer ∪ blue.rows last
  blue_end : t.blue = blue.outer ∪ red.rows last
  red_inside : ∀ j, red.occ j ⊆ range (K+D)
  red_full : ∀ j, (red.occ j).card = K
  blue_inside : ∀ j, blue.occ j ⊆ range (K+D)
  blue_full : ∀ j, (blue.occ j).card = K

variable {K D a : ℕ} {s : Line (K+D) (21*a)} {t : Line (K+D) (7*a)}
    (R : TwoPhases K D a s t)

namespace TwoPhases

variable {l u r b z : ℕ}
theorem red_colors (h : R.red.Block l u r b z) :
    r ∈ t.red ∧ b ∈ t.blue ∧ z ∈ t.red := by
  rw [R.red_end,R.blue_end]
  exact ⟨mem_union_left _ h.left,mem_union_right _ h.middle,mem_union_left _ h.right⟩

theorem blue_colors (h : R.blue.Block l u r b z) :
    r ∈ t.blue ∧ b ∈ t.red ∧ z ∈ t.blue := by
  rw [R.red_end,R.blue_end]
  exact ⟨mem_union_left _ h.left,mem_union_right _ h.middle,mem_union_left _ h.right⟩

theorem wall (h : R.red.Block l u r b z) {i : ℕ} (hi : i ∈ ({r,b,z} : Finset ℕ)) :
    i ∈ R.blue.walls := by
  rw [R.blue_walls]
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact mem_union_left _ h.left
  · exact mem_union_right _ h.middle
  · exact mem_union_left _ h.right

theorem distinct {l' u' r' b' z' : ℕ} (h : R.red.Block l u r b z)
    (h' : R.blue.Block l' u' r' b' z') :
    Disjoint ({r,b,z} : Finset ℕ) {r',b',z'} := by
  refine disjoint_left.mpr ?_
  intro i hi hi'
  have hw := R.wall h hi
  have pos := R.blue.pos
  have hno {k : Kind} (hm : i ∈ R.blue.rows k) : False := by
    have := R.blue.clear k i hm i hw
    have : 0 < size k*a := Nat.mul_pos (by cases k <;> decide) pos
    unfold Separate at *
    omega
  have hn (hm : i ∈ R.blue.outer) : False :=
    (mem_union.mp hm).elim hno hno
  simp only [mem_insert,mem_singleton] at hi'
  rcases hi' with rfl | rfl | rfl
  · exact hn h'.left
  · exact hno h'.middle
  · exact hn h'.right

/-- If the neighboring red tests succeeded, their outside children
enclose the blue parent with less than two units of additional space.
No other parent or barrier can lie between them. -/
theorem blue_window {x L U : ℕ} (hx : x ∈ s.blue)
    (hl : L ∈ R.blue.walls) (hu : U ∈ R.blue.walls)
    (below : L+7*a ≤ x) (above : x+21*a ≤ U)
    (nearL : x < L+8*a) (nearU : U < x+22*a) :
    R.blue.Window (L+7*a) U x := by
  have hstart : x ∈ R.blue.rows parent := by rwa [R.blue_start]
  have pos := R.blue.pos
  have side (y : ℕ) (hy : y ∈ R.blue.walls) :
      y+7*a ≤ x ∨ x+21*a ≤ y := (R.blue.clear parent x hstart y hy).symm
  have sub (y : ℕ) (hy : y ∈ R.blue.walls) : y ∈ t.all := by
    rw [R.blue_walls] at hy
    rw [Line.all,R.red_end,R.blue_end]
    exact (mem_union.mp hy).elim (fun h => mem_union_left _ (mem_union_left _ h))
      (fun h => mem_union_right _ (mem_union_right _ h))
  have top := t.top U (sub U hu)
  refine ⟨by omega, .inr ⟨L,hl,rfl⟩, .inr hu, ?_, ?_⟩
  · intro y hy
    have := side y hy
    by_cases h : y = L
    · omega
    by_cases h' : y = U
    · omega
    have := t.apart y (sub y hy) L (sub L hl) h
    have := t.apart y (sub y hy) U (sub U hu) h'
    unfold Separate at *
    omega
  · ext y
    rw [Phase.localRows, mem_filter,mem_singleton]
    constructor
    · rintro ⟨hy,hlo,hhi⟩
      by_contra hn
      have : y+21*a ≤ U ∨ U+7*a ≤ y := R.blue.clear parent y hy U hu
      rw [R.blue_start] at hy
      have := s.apart y (mem_union_right _ hy) x (mem_union_right _ hx) hn
      unfold Separate at *
      omega
    · rintro rfl
      exact ⟨hstart,by omega⟩

end TwoPhases
end DSA.Hardness.Spacing
