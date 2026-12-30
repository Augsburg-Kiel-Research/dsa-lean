/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallFrequency
public import DSA.SmallSieve

@[expose] public section

/-!
# Energy of the residue-window coefficients

When the window is longer than a common period, whole periods cancel
at every nonzero frequency. The remaining partial period has energy
at most its length times the size of the grid.
-/
namespace DSA.Small
open Finset
noncomputable section

variable {b c u : ℕ} {x : ℚ}

theorem kernel_mod (hb : 0 < b) (hx : x ∈ modes b) (u : ℕ) :
    kernel u x = kernel (u % b) x := by
  obtain ⟨hl,hu,z,hz⟩ := (mem_modes hb).mp hx
  have hn : wave x ≠ 1 := by
    intro he
    obtain ⟨v,rfl⟩ := (wave_one_iff x).mp he
    have hl' : 0 < v := by exact_mod_cast hl
    have hu' : v < 1 := by exact_mod_cast hu
    omega
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [kernel_mul,kernel_mul]
  have hw : x * (u:ℚ) = x * (↑(u%b):ℚ) + (↑(z * ↑(u/b)) : ℚ) := by
    rw [Int.cast_mul,Int.cast_natCast,← hz,mul_assoc,← mul_add]
    exact congrArg (x * ·) (by exact_mod_cast (Nat.mod_add_div u b).symm)
  rw [hw,wave_add,wave_int,mul_one]

theorem grid_pair (hb : 0 < b) {i j : ℕ} (hi : i < b) (hj : j < b) :
    ∑ x ∈ grid b, wave (x * (i-j:ℚ)) = if i=j then (b:ℂ) else 0 := by
  have he : (b:ℤ) ∣ (i:ℤ) - j ↔ i=j := by
    rw [← Nat.modEq_iff_dvd]
    change j % b = i % b ↔ i=j
    rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,eq_comm]
  rw [show (i-j:ℚ) = ↑((i:ℤ) - j) by push_cast; rfl,grid_sum hb]
  simp only [he]

theorem grid_square (hb : 0 < b) (hu : u ≤ b) :
    ∑ x ∈ grid b, ‖kernel u x‖^2 = (u:ℝ)*b := by
  have he (x : ℚ) : (↑(‖kernel u x‖^2) : ℂ) =
      ∑ ij ∈ range u ×ˢ range u, wave (x * (ij.1-ij.2:ℚ)) := by
    rw [kernel_square,sum_product]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,he]
  rw [sum_comm,sum_product]
  calc
    _ = ∑ _i ∈ range u, (b:ℂ) := by
      apply sum_congr rfl
      intro i hi
      have hh (j : ℕ) (hj : j ∈ range u) :=
        grid_pair hb ((mem_range.mp hi).trans_le hu) ((mem_range.mp hj).trans_le hu)
      exact (sum_congr rfl hh).trans (by simp [hi])
    _ = _ := by simp

theorem modes_square (hb : 0 < b) (u : ℕ) :
    ∑ x ∈ modes b, ‖kernel u x‖^2 ≤ (u:ℝ)*b := by
  calc
    _ = ∑ x ∈ modes b, ‖kernel (u%b) x‖^2 := by
      apply sum_congr rfl
      intro x hx
      rw [kernel_mod hb hx u]
    _ ≤ ∑ x ∈ grid b, ‖kernel (u%b) x‖^2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = _ := grid_square hb (Nat.mod_lt u hb).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mod_le u b) (Nat.cast_nonneg _)

theorem cross_square (hb : 0 < b) (hc : 0 < c) (u : ℕ) :
    ∑ x ∈ modes b ∩ modes c, ‖kernel u x‖^2 ≤ (u:ℝ)*(b.gcd c) :=
  (sum_le_sum_of_subset_of_nonneg (modes_inter hb hc) (fun _ _ _ => sq_nonneg _)).trans
    (modes_square (Nat.gcd_pos_of_pos_left _ hb) u)

end
end DSA.Small
