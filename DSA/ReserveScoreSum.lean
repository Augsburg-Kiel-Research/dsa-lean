/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveScore
public import DSA.ReserveTolerances

/-!
# Summing tested widths over sources

Every atom occurs at a single source, its row's most recent stop.
The normalized error allowed to the virtual tests follows from
summing the deviations over these source depths.
-/

@[expose] public section

namespace DSA.Parameters.Trial
open Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ) (d : ℕ) (j : RequestTest D)

theorem reserveScore_sum (draws : RowId D → ℕ → Raw D) :
    (∑ s ∈ range (d+1), ∑ r, T.reserveScore y z t d s j r (draws r s)) =
      ∑ x, T.reserveTerm y z t d j x
        (draws ((T.mesh y).rowId x) (T.lastDraw y t ((T.mesh y).rowId x) d)) := by
  rw [sum_comm]
  rw [← sum_fiberwise univ (T.mesh y).rowId (fun x =>
    T.reserveTerm y z t d j x
      (draws ((T.mesh y).rowId x) (T.lastDraw y t ((T.mesh y).rowId x) d)))]
  apply sum_congr rfl
  intro r _
  have hs : T.lastDraw y t r d ∈ range (d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (T.lastDraw_le y t r d))
  simp only [reserveScore,sum_ite_eq,hs,ite_true]
  apply sum_congr rfl
  intro x hx
  rw [show (T.mesh y).rowId x = r from (mem_filter.mp hx).2]

theorem reserveScore_mean :
    (∑ s ∈ range (d+1), ∑ r, mean (T.reserveScore y z t d s j r)) =
      ∑ x, mean (T.reserveTerm y z t d j x) := by
  simp only [mean,div_eq_mul_inv,← sum_mul]
  rw [sum_comm (s := (univ : Finset (T.Atom y)))]
  conv_lhs =>
    enter [1,2,s]
    rw [sum_comm]
  rw [sum_comm]
  exact congrArg (· * (Fintype.card (Raw D) : ℚ)⁻¹) (sum_congr rfl fun v _ =>
    T.reserveScore_sum y z t d j (fun _ _ => v))

noncomputable def reservePlayed (x : T.Atom y) :=
  T.reserveTerm y z t d j x
    (T.coinAt z t ((T.mesh y).rowId x) (T.lastDraw y t ((T.mesh y).rowId x) d))

variable {T y z t d}

theorem ReserveTests.total (hr : T.ReserveTests y z t) (hd : d+1 < stages D)
    (hc : T.hasCopy (d+1) t) :
    (∑ x, T.reservePlayed y z t d j x) ≤
      (∑ x, mean (T.reserveTerm y z t d j x)) + Scales.error (base D) / ((D : ℚ) + 1) := by
  have hh := sum_le_sum (s := range (d+1)) (fun s hs =>
    hr d hd hc s (Nat.le_of_lt_succ (mem_range.mp hs)) j)
  rw [T.reserveScore_sum y z t d j (T.coinAt z t),sum_add_distrib,reserveScore_mean,
    sum_const,card_range,nsmul_eq_mul] at hh
  have hb := base_large T.large
  have hd' := T.large
  have hp : stages D ≤ base D := (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6))
  exact hh.trans (add_le_add le_rfl (tolerance (by omega) (hd.le.trans hp) (by omega)))

end DSA.Parameters.Trial
