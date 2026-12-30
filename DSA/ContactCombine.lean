/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactReserve

@[expose] public section

/-!
# Combine the individual and exceptional placements
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {p : Params} {X : Instance ι} {y : ι → ℝ} {H : ℝ} {m : Finset ι}

def cap (p : Params) (H : ℝ) := anchor p H+p.W
def extra (p : Params) := (1+(p.a:ℝ))*p.a

theorem cap_ge (p : Params) (h : 1 ≤ H) : 1 ≤ cap p H := by
  unfold cap anchor
  nlinarith [error p,positive p]

theorem extra_pos (p : Params) : 0 ≤ extra p :=
  mul_nonneg (by linarith [error p]) (error p).le

omit [Fintype ι] in
theorem col_top (p : Params) (hy : X.Fits y H) (i : ι) :
    cut p (col p y i)+p.W ≤ cap p H := by
  have hh : 0 < (1+(p.a:ℝ))*X.height i :=
    mul_pos (by linarith [error p]) (X.height_pos i)
  apply add_le_add_left _ _
  exact (left p (anchor_pos p (hy.bottom i))).trans
    ((le_add_of_nonneg_right hh.le).trans (headroom p hy i))

theorem reserve_bounds (hy : X.Fits y H) {i : ι} (hi : i ∉ small p X) :
    0 ≤ reserve p X y i ∧ reserve p X y i+X.height i ≤ cap p H :=
  ⟨(anchor_pos p (hy.bottom i)).trans (reserve_low _ _ _ _),
    (reserve_high hy hi).trans ((headroom p hy i).trans (le_add_of_nonneg_right (positive p).le))⟩

variable (T : Strip X (medium p X ∩ m) (extra p))

def address (y : ι → ℝ) (H : ℝ) (i : ι) :=
  if i ∈ medium p X ∩ m then cap p H+T.y i else reserve p X y i

theorem collision (hy : X.Fits y H) {i j : ι} (hi : i ∉ small p X) (hj : j ∉ small p X)
    (hn : i ≠ j) (hm : X.Meet i j) :
    Separate (address T y H i) (X.height i) (address T y H j) (X.height j) := by
  unfold address
  split <;> split
  · rename_i h g
    rcases T.sep _ h _ g hn hm with he|he
    · left; linarith
    · right; linarith
  · rename_i h _
    right
    linarith [(reserve_bounds hy hj).2,(T.bounds i h).1]
  · rename_i _ g
    left
    linarith [(reserve_bounds hy hi).2,(T.bounds j g).1]
  · rcases order p hy hn hm with he|he
    · exact Or.inl ((reserve_high hy hi).trans (he.trans (reserve_low _ _ _ _)))
    · exact Or.inr ((reserve_high hy hj).trans (he.trans (reserve_low _ _ _ _)))

def columns (hy : X.Fits y H) (hH : 1 ≤ H) (hc : ∀ t, charge p X m t ≤ p.a)
    (T : Strip X (medium p X ∩ m) (extra p)) :
    Columns X (small p X) p.W (cap p H+extra p) p.a where
  height := (cap_ge p hH).trans (le_add_of_nonneg_right (extra_pos p))
  cost := (error p).le
  address := address T y H
  bounds i hi := by
    unfold address
    split
    · rename_i h
      rw [add_assoc]
      exact ⟨add_nonneg (zero_le_one.trans (cap_ge p hH)) (T.bounds i h).1,
        add_le_add_right (T.bounds i h).2 _⟩
    · exact ⟨(reserve_bounds hy hi).1,(reserve_bounds hy hi).2.trans
        (le_add_of_nonneg_right (extra_pos p))⟩
  big _ hi _ hj := collision T hy hi hj
  keep := keep p X y m
  subset := kept p X y m
  col := col p y
  left := cut p
  apart := apart p
  inside i _ := ⟨mul_nonneg (Nat.cast_nonneg _) (positive p).le,
    (col_top p hy i).trans (le_add_of_nonneg_right (extra_pos p))⟩
  free i hi j hj hm := by
    unfold address
    split
    · rename_i h
      exact Or.inr ((col_top p hy i).trans (le_add_of_nonneg_right (T.bounds j h).1))
    · exact reserve_free hy hi hj (by assumption) hm
  load := cell_load p hy (kept p _ _ _)
  lost := lost hy hc

end
end DSA.Batch.Contact
