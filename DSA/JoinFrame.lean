/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFractional

@[expose] public section

/-!
# Reserving one cell of clearance on both sides

The unmarked requests are shifted upwards by W inside their
dilated intervals. The two margins suffice for every cell
meeting a marked request to miss all simultaneous reservations.
-/
namespace DSA.Join.Transport
open Finset Batch
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {X : Instance ι} {y : ι → ℝ} {a W H : ℝ}

theorem frame (hy : X.Fits y H) (hH : 1 ≤ H) (ha : 0 ≤ a) (hw : 0 < W)
    (T : Finset ι) (ht : ∀ i ∉ T, 2*W ≤ a * X.height i) :
    Nonempty (Change.Split X T W ((1+a)*H + W) 0) := by
  let z (i : ι) := (1+a)*y i + if i ∈ T then 0 else W
  have hh : 1 ≤ 1+a := by linarith
  have hz (i : ι) : 0 ≤ z i := by
    have := hy.bottom i
    unfold z
    split <;> positivity
  have htop (i : ι) : z i + X.height i ≤ (1+a)*H + W := by
    have hp := mul_le_mul_of_nonneg_left (hy.top i) (zero_le_one.trans hh)
    unfold z
    split <;> linarith [mul_nonneg ha (X.height_pos i).le]
  have sep (i j : ι) (hn : i ≠ j) (hm : X.Meet i j) :
      Separate (z i) (X.height i) (z j) (X.height j) := by
    have step {b c : ι} (h : y b + X.height b ≤ y c) : z b + X.height b ≤ z c := by
      have hp := mul_le_mul_of_nonneg_left h (zero_le_one.trans hh)
      unfold z
      split
      · split <;> linarith [mul_nonneg ha (X.height_pos b).le]
      · rename_i hb
        split <;> linarith [ht b hb]
    exact (hy.sep _ _ hn hm).imp step step
  refine ⟨le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le hh hH) hw.le,
    le_rfl,hw,z,fun i _ => ⟨hz i,htop i⟩,fun i _ j _ => sep i j,T,Subset.refl _,
    ?_,fun i _ j _ => sep i j,?_,?_⟩
  · intro i hi
    refine ⟨hz i,?_⟩
    rw [show z i = (1+a)*y i by simp [z,hi]]
    linarith [mul_le_mul_of_nonneg_left (hy.top i) (zero_le_one.trans hh),
      mul_nonneg ha (X.height_pos i).le]
  · intro i hi j hj hm
    simp only [z,ite_eq_left hi,ite_eq_right hj,add_zero]
    rcases hy.sep i j (fun h => hj (h ▸ hi)) hm with h|h
    · left
      linarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans hh),mul_nonneg ha (X.height_pos i).le]
    · exact Or.inr (by linarith [mul_le_mul_of_nonneg_left h (zero_le_one.trans hh),ht _ hj])
  · intro t
    simp [active,total]

end
end DSA.Join.Transport
