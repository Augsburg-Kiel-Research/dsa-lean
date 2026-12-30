/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.JoinResults
public import DSA.JoinPowerLaw
import DSA.Hardness.TimeTransferPeak

@[expose] public section

/-!
# No positive power saving for either joining operation

In the minimum-height pair example the number of labels grows at most
logarithmically with the peak. Even a polynomial in that count cannot
compensate for a fixed positive saving in the exponent of the peak.
-/

namespace DSA.Hardness.Joining
open Join Join.BatchPair TimeTransfer Filter

variable {c δ : ℝ}

/-- The comparison is uniform for all factors between one and the
queue bound. The integer example will use its fixed final height. -/
private theorem threshold (hc : 0 < c) (hd : 0 < δ) (m : ℝ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∀ {S : ℕ} {P u : ℝ}, n ≤ S → (S : ℝ) ≤ P →
      1 ≤ u → u ≤ 26 * (Nat.clog 2 S : ℝ) →
      c * u^m * P^(1-δ) < P / (285600 * (Nat.clog 2 S : ℝ)) := by
  let r := max m 0
  let E := c * (52 : ℝ)^r * (285600 * 2)
  have he : 0 < E := by unfold E; positivity
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((quasi_little (r+1) hd).def (show 0 < (E+1)⁻¹ by positivity))
  refine ⟨max 2 k,le_max_left _ _,?_⟩
  intro S P u hS hP hu upper
  have two : 2 ≤ S := (le_max_left _ _).trans hS
  have pos := zero_lt_one.trans_le (lg_one two)
  have s : 0 < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have p := s.trans_le hP
  have hL := (log_bounds two).2
  have hLpos := pos.trans_le (log_bounds two).1
  have factor : u^m ≤ (52 * lg S)^r :=
    (Real.rpow_le_rpow_of_exponent_le hu (le_max_left _ _)).trans
      (Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _))
  have small := hk S ((le_max_right _ _).trans hS)
  rw [quasi,power,Real.norm_of_nonneg (Real.rpow_nonneg pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg s.le _)] at small
  have strict : E * (lg S)^(r+1) < (S : ℝ)^δ :=
    (mul_lt_mul_of_pos_right (lt_add_one E) (Real.rpow_pos_of_pos pos (r+1))).trans_le
      ((le_inv_mul_iff₀ (by positivity : 0 < E+1)).mp small)
  have bound : c * u^m * (285600 * (Nat.clog 2 S : ℝ)) < P^δ := by
    calc
      _ ≤ c * (52 * lg S)^r * (285600 * (2 * lg S)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left factor hc.le)
          (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity) (by positivity)
      _ = E * (lg S)^(r+1) := by
        rw [Real.mul_rpow (by norm_num) pos.le,Real.rpow_add pos,Real.rpow_one]
        unfold E
        ring
      _ < _ := strict.trans_le (Real.rpow_le_rpow s.le hP hd.le)
  rw [lt_div_iff₀ (by positivity),mul_right_comm]
  exact (mul_lt_mul_of_pos_right bound (Real.rpow_pos_of_pos p (1-δ))).trans_eq
    (by rw [← Real.rpow_add p,add_sub_cancel,Real.rpow_one])

/-- For every positive saving, both local laws fail. The pair law
also fails with a polynomial allowance for the number of queues.
The coefficient and the polynomial exponent are arbitrary. -/
theorem no_power_saving (hc : 0 < c) (hd : 0 < δ) (m : ℝ) :
    ¬ LabeledTarget c m δ ∧ ¬ PairTarget c m δ ∧ ¬ IntegerTarget c m δ := by
  obtain ⟨n,hn,limit⟩ := threshold hc hd m
  obtain ⟨I,J,A,fi,fj,fa,X,Y,f,t,a,op,_,_,hp,labels,gap⟩ := shortest_pairs n
  have large : 1 ≤ X.peak :=
    (show (1:ℚ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)).trans hp
  have bits : n ≤ ⌊X.peak⌋₊ := Nat.le_floor hp
  have floor : (⌊X.peak⌋₊ : ℝ) ≤ (X.peak : ℝ) := by
    exact_mod_cast Nat.floor_le X.peak_nonneg
  have pos : 0 < (Nat.clog 2 ⌊X.peak⌋₊ : ℝ) :=
    Nat.cast_pos.mpr (Nat.clog_pos (by decide : 1 < 2) (hn.trans bits))
  have loss : (X.peak : ℝ) / (285600 * (Nat.clog 2 ⌊X.peak⌋₊ : ℝ)) ≤ opt Y - opt X := by
    apply le_trans _ (le_sub_iff_add_le'.mpr gap)
    exact div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr X.peak_nonneg) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num) pos.le)
  refine ⟨?_,?_,?_⟩
  · intro law
    let : Nonempty A := ⟨a⟩
    have low : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    have upper : (Fintype.card A : ℝ) ≤ 26 * (Nat.clog 2 ⌊X.peak⌋₊ : ℝ) := by
      exact_mod_cast labels
    have failed := (limit bits floor low upper).trans_le loss
    exact failed.not_ge (by simpa only [Rat.cast_one,mul_one] using law op large)
  · intro law
    have one : 1 ≤ (Nat.clog 2 ⌊X.peak⌋₊ : ℝ) :=
      (lg_one (hn.trans bits)).trans (log_bounds (hn.trans bits)).1
    have failed := (limit bits floor (le_refl 1) (by linarith)).trans_le loss
    exact failed.not_ge (by simpa only [Rat.cast_one] using law (pairs op) large)
  · intro law
    obtain ⟨r,hr,hr',arbitrarily_large⟩ := integer_pairs
    obtain ⟨N,hN,ι,τ,fi',fj',U,V,g,T,join,_,peak,_,gain⟩ := arbitrarily_large n
    have low : 1 ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have one := (lg_one (hn.trans hN)).trans (log_bounds (hn.trans hN)).1
    have upper : (r : ℝ) ≤ 26 * (Nat.clog 2 N : ℝ) := by
      have : (r : ℝ) ≤ 4 := by exact_mod_cast hr'
      linarith
    have failed := (limit hN le_rfl low upper).trans_le (le_sub_iff_add_le'.mpr gain)
    have big : 1 ≤ U.peak := by rw [peak]; exact_mod_cast (show 1 ≤ N by omega)
    exact failed.not_ge (by simpa only [peak,Rat.cast_natCast] using law join big)

end DSA.Hardness.Joining
