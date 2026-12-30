/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinBoxLow

@[expose] public section

/-!
# Average load at the boundaries of phases

For this array the total duration measured in phases is at least
the sum of the weights. This gives the peak lower estimate needed
for the matching upper bound on the grid.
-/

namespace DSA.Join.Phases
open Finset
open scoped Classical

namespace Schedule

variable {α : Type} [Fintype α] {m R : ℕ} (T : Schedule α m R)

theorem duration (i : α) :
    (∑ p ∈ range R, if i ∈ T.live (p*m) then 1 else 0) = T.leave i - T.enter i := by
  have he : (range R).filter (fun p => i ∈ T.live (p*m)) = Ico (T.enter i+1) (T.leave i+1) := by
    ext p
    rw [mem_filter,mem_range,T.endpoint,mem_Ico]
    have := T.bound i
    omega
  rw [← sum_filter,he]
  simp

theorem duration_bound : ∑ i, (T.leave i - T.enter i) ≤ R*T.peak := by
  simp only [← T.duration]
  rw [sum_comm]
  have hh (p : ℕ) : (∑ i, if i ∈ T.live (p*m) then 1 else 0) ≤ T.peak := by
    rw [← sum_filter,show univ.filter (fun i => i ∈ T.live (p*m)) = T.live (p*m) by ext; simp]
    simpa using T.live_le (p*m)
  simpa using sum_le_card_nsmul (range R)
    (fun p => ∑ i, if i ∈ T.live (p*m) then 1 else 0) T.peak (fun p _ => hh p)

end Schedule

namespace Blocks

theorem average (h : ℕ) : (h+1)*size h^2 ≤ 8*(table h).peak := by
  have hl (i : Job h) : (table h).w i ≤ (table h).leave i - (table h).enter i := by
    change d i.1 ≤ 2*last i - (2*first i+1)
    have := first_bounds i
    have := last_bounds i
    omega
  have hh := (sum_le_sum (s := univ) (fun i _ => hl i)).trans (table h).duration_bound
  apply Nat.le_of_mul_le_mul_right _ (size_pos h)
  calc
    _ = (h+1)*size h^3 := by ring
    _ = _ := (weight h).symm
    _ ≤ _ := Nat.mul_le_mul_left 4 hh
    _ = _ := by ring

theorem log_lower (h : ℕ) : h+1 ≤ (2*(table h).peak).log2 := by
  have hp := peak_large h
  by_contra! hlt
  have hh := (Nat.log2_lt (by omega : 2*(table h).peak ≠ 0)).mp hlt
  have hk := (peak_bounds h).1
  conv_lhs at hk => rw [size_pow,← pow_mul]
  have he : 2^(h+1) ≤ 2^(2*(h+1)*2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem upper_order (h : ℕ) :
    ((h+1)*size h)^2 ≤ 8*(table h).peak*(2*(table h).peak).log2 := by
  calc
    _ = ((h+1)*size h^2)*(h+1) := by ring
    _ ≤ _ := Nat.mul_le_mul (average h) (log_lower h)

end Blocks
end DSA.Join.Phases
