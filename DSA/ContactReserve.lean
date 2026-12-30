/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactLoss

@[expose] public section

/-!
# Large requests on the grid

Rounding the bottom consumes at most W. A second W of slack
ensures the cell of a higher envelope cannot be blocked.
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] (p : Params) (X : Instance ι) (y : ι → ℝ)

def reserve (j : ι) := if j ∈ medium p X then anchor p (y j)
  else cut p (col p y j)+p.W

variable {p X y} {H : ℝ} {m : Finset ι}

theorem big_height {j : ι} (hj : j ∉ small p X) (hn : j ∉ medium p X) :
    2*(p.W:ℝ) ≤ (p.a:ℝ)*X.height j := by
  have hh : p.u < X.height j := lt_of_not_ge fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
  have he : 2*p.W/p.a ≤ X.height j := le_of_not_gt fun h =>
    hn (mem_filter.mpr ⟨mem_univ _,hh,h⟩)
  rw [mul_comm (p.a:ℝ)]
  simpa using (Rat.cast_le (K := ℝ)).mpr ((div_le_iff₀ p.pos).mp he)

theorem reserve_low (p : Params) (X : Instance ι) (y : ι → ℝ) (i : ι) :
    anchor p (y i) ≤ reserve p X y i := by
  unfold reserve
  split
  · exact le_rfl
  · exact (right p _).le

theorem reserve_high (hy : X.Fits y H) {j : ι} (hj : j ∉ small p X) :
    reserve p X y j+X.height j ≤ anchor p (y j)+(1+(p.a:ℝ))*X.height j := by
  unfold reserve
  split
  · nlinarith [error p,X.height_pos j]
  · rename_i hn
    have hl : cut p (col p y j) ≤ anchor p (y j) := left p (anchor_pos p (hy.bottom j))
    linarith [big_height hj hn,positive p]

theorem reserve_free (hy : X.Fits y H) {i j : ι} (hi : i ∈ keep p X y m)
    (hj : j ∉ small p X) (hn : j ∉ medium p X ∩ m) (hm : X.Meet i j) :
    Separate (reserve p X y j) (X.height j) (cut p (col p y i)) p.W := by
  unfold reserve
  split
  · rename_i h
    exact obstruction p hy hi (mem_sdiff.mpr ⟨h,fun he => hn (mem_inter.mpr ⟨h,he⟩)⟩) hm
  · rename_i h
    have hl (k : ι) : cut p (col p y k) ≤ anchor p (y k) := left p (anchor_pos p (hy.bottom k))
    have hr (k : ι) : anchor p (y k) < cut p (col p y k)+p.W := right p _
    have hd : i ≠ j := fun e => hj (e ▸ kept p X y m hi)
    rcases order p hy hd hm with ho|ho
    · right
      have hh := mul_pos (show 0 < 1+(p.a:ℝ) by linarith [error p]) (X.height_pos i)
      have hc : col p y i ≤ col p y j := by
        by_contra! h'
        linarith [ordered p h',hr j,hl i]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
        (positive p).le) _
    · left
      linarith [big_height hj h,hl j,hr i]

end
end DSA.Batch.Contact
