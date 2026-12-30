/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxFill

@[expose] public section

/-!
# Ordinary stacking from the computed ranks

The box number and offset are the quotient and remainder of the
weighted rank. The nominal height bound counts occupied quotients,
including the potentially incomplete last one.
-/

namespace DSA.Box
open Finset

variable {ι : Type} {X : Instance ι} {A : Finset ι} {key r : ι → ℚ} {B ε : ℚ}

theorem Ranked.nominal (hr : Ranked X A key r) (hB : 0 < B) :
    ((A.image (fun i => ⌊r i / B⌋₊)).card : ℚ)*B ≤ (∑ i ∈ A, X.height i) + B := by
  let total := ∑ i ∈ A, X.height i
  have ht : 0 ≤ total := sum_nonneg (fun i _ => (X.pos i).le)
  have hc : (A.image (fun i => ⌊r i/B⌋₊)).card ≤ ⌊total/B⌋₊ + 1 := by
    rw [← card_range (⌊total/B⌋₊ + 1)]
    apply card_le_card
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hu : r i ≤ total := (le_add_of_nonneg_right (X.pos i).le).trans (hr.high i hi)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hu hB.le)))
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hB.le).trans
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add_left ((le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg ht hB.le))) _

theorem Ranked.filling (hr : Ranked X A key r) (hB : 0 < B) (hh : ∀ i ∈ A, X.height i ≤ ε) :
    Filling X A B ε (fun i => ⌊r i / B⌋₊) (fun i => r i - (⌊r i/B⌋₊:ℚ)*B) := by
  refine ⟨card_image_le,hr.nominal hB,?_,?_,?_⟩
  · intro i hi
    exact sub_nonneg.mpr ((le_div_iff₀ hB).mp (Nat.floor_le (div_nonneg (hr.low _ hi) hB.le)))
  · intro i hi
    have hu := (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one (r i / B))
    linarith [hh i hi]
  · intro i hi j hj hij he
    rw [he]
    rcases hr.sep i hi j hj hij with h | h <;> [left; right] <;> linarith

end DSA.Box
