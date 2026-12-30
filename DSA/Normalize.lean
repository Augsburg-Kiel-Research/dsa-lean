/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Parameters
public import DSA.TimeVirtual

@[expose] public section

/-!
# Normalizing one trial

Only requests strictly above the tiny threshold are rounded. The envelopes
used to mark time have a separate height, so that the nominal heights
remain available to the actual sweep.
-/
namespace DSA.Parameters
open Finset Rounding

def error (D : ℕ) : ℚ := 1 / base D
def tau (D : ℕ) : ℚ := 1 / precision D (base D)
def tiny (D : ℕ) : ℚ := 1 / tinyDen D (base D)
def enlargement (D : ℕ) := 1 + 4*error D
def scale (D : ℕ) (H : ℚ) := enlargement D * ratio D * H
def nominal (D : ℕ) (x : ℚ) :=
  if x ≤ tiny D then x else
    tiny D * ratio D ^ index (tiny D) (ratio D) x (classes D)

variable {D : ℕ} {x H : ℚ}

theorem error_pos (hd : 1024 ≤ D) : 0 < error D := by
  have hb : 0 < base D := lt_of_lt_of_le (by omega) (base_large hd)
  unfold error
  positivity

theorem error_le (hd : 1024 ≤ D) : error D ≤ 1 / (D : ℚ) := by
  have h := base_large hd
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < D by omega))
    (by exact_mod_cast (show D ≤ base D by omega))

theorem tau_pos (hd : 1024 ≤ D) : 0 < tau D := by
  have hh := precision_pos D (lt_of_lt_of_le (by omega) (base_large hd))
  unfold tau
  positivity

theorem tiny_pos (hd : 1024 ≤ D) : 0 < tiny D := by
  have hh := precision_pos D (lt_of_lt_of_le (by omega) (base_large hd))
  unfold tiny tinyDen
  positivity

theorem enlargement_ge (D : ℕ) : 1 ≤ enlargement D := by
  unfold enlargement error
  exact le_add_of_nonneg_right (by positivity)

theorem scale_ge (D : ℕ) (hH : 0 ≤ H) : H ≤ scale D H :=
  le_mul_of_one_le_left hH (one_le_mul_of_one_le_of_one_le (enlargement_ge D) (ratio_ge D))

theorem nominal_spec (hd : 1024 ≤ D) (h : 0 ≤ x) (hx : x ≤ 1) :
    x ≤ nominal D x ∧ nominal D x ≤ ratio D * x := by
  have hreach : 1 ≤ tiny D * ratio D ^ classes D := by
    rw [classes,pow_mul,tiny,one_div,inv_mul_eq_div]
    have hp : (0 : ℚ) < tinyDen D (base D) := by
      have hh := precision_pos D (lt_of_lt_of_le (by omega) (base_large hd))
      unfold tinyDen
      positivity
    rw [one_le_div hp]
    exact (show (tinyDen D (base D) : ℚ) ≤ 2 ^ bits D by exact_mod_cast tiny_le hd).trans
      (pow_le_pow_left₀ (by norm_num) (doubles (by omega : 0 < D)) _)
  unfold nominal
  split
  · exact ⟨le_rfl,le_mul_of_one_le_left h (ratio_ge _)⟩
  · rename_i hn
    exact index_spec (tiny_pos hd) (ratio_ge _) (not_le.mp hn).le _ (hx.trans hreach)

theorem tau_le (hd : 1024 ≤ D) : 2 * tau D ≤ error D := by
  have hb : 0 < base D := lt_of_lt_of_le (by omega) (base_large hd)
  have hc : 2 * base D ≤ precision D (base D) := by
    refine le_trans (Nat.mul_le_mul (by decide : 2 ≤ 10^5)
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)) ?_
    exact le_trans (Nat.le_mul_of_pos_right _ (count_pos hb (D+1)))
      (Nat.le_mul_of_pos_right _ (destinations_pos D (base D)))
  have hp := precision_pos D hb
  unfold tau error
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul,mul_one]
  exact_mod_cast hc

variable {ι : Type} [Fintype ι] {X : Instance ι}

structure Trial (X : Instance ι) (D : ℕ) (H : ℚ) : Prop where
  large : 1024 ≤ D
  positive : 0 < H
  peak : X.peak ≤ H

namespace Trial

variable (T : Trial X D H)

include T in
theorem scale_pos : 0 < scale D H := T.positive.trans_le (scale_ge D T.positive.le)

include T in
theorem relative (i : ι) : 0 < X.height i / scale D H ∧ X.height i / scale D H ≤ 1 :=
  ⟨div_pos (X.pos i) T.scale_pos, (div_le_one T.scale_pos).mpr
    ((X.height_le_peak i).trans (T.peak.trans (scale_ge D T.positive.le)))⟩

include T in
theorem nominal_bounds (i : ι) :
    X.height i / scale D H ≤ nominal D (X.height i / scale D H) ∧
    nominal D (X.height i / scale D H) ≤ ratio D * (X.height i / scale D H) :=
  nominal_spec T.large (T.relative i).1.le (T.relative i).2

def rounded := X.resize (fun i => nominal D (X.height i / scale D H))
  fun i => (T.relative i).1.trans_le (T.nominal_bounds i).1

def envelopes := T.rounded.scale (enlargement D) (zero_lt_one.trans_le (enlargement_ge D))

theorem envelope_le (i : ι) : T.envelopes.height i ≤ X.height i / H := by
  have h := zero_lt_one.trans_le (enlargement_ge D)
  have hr := zero_lt_one.trans_le (ratio_ge D)
  have hh := T.positive
  apply (mul_le_mul_of_nonneg_left (T.nominal_bounds i).2 h.le).trans
  unfold scale
  exact le_of_eq (by field_simp)

theorem peak_le : T.envelopes.peak ≤ 1 := by
  apply Instance.peak_le
  intro t
  change (∑ i ∈ X.live t, T.envelopes.height i) ≤ 1
  apply (sum_le_sum fun i _ => T.envelope_le i).trans
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_one T.positive).mpr ((X.load_le_peak t).trans T.peak)

theorem rounded_peak : T.rounded.peak ≤ 1 := by
  apply Instance.peak_le
  intro t
  apply le_trans _ ((T.envelopes.load_le_peak t).trans T.peak_le)
  exact sum_le_sum fun i _ => le_mul_of_one_le_left (T.rounded.pos i).le (enlargement_ge D)

theorem envelope_pack {y : ι → ℝ} (hy : X.Fits y H) :
    T.envelopes.Fits (fun i => (H : ℝ)⁻¹ * y i) 1 := by
  have hp : (0 : ℝ) < H := by exact_mod_cast T.positive
  have h := hy.dilate (Y := T.envelopes) (c := (H : ℝ)⁻¹)
    (inv_nonneg.mpr hp.le) (fun _ _ h => h) (fun i => by
      rw [← div_eq_inv_mul]
      exact_mod_cast T.envelope_le i)
  rwa [inv_mul_cancel₀ hp.ne'] at h

theorem recover {y : ι → ℝ} {C : ℝ} (hy : T.rounded.Fits y C) :
    X.Fits (fun i => (scale D H : ℝ) * y i) (scale D H * C) :=
  hy.dilate (by exact_mod_cast T.scale_pos.le) (fun _ _ h => h)
    (fun i => by exact_mod_cast (div_le_iff₀' T.scale_pos).mp (T.nominal_bounds i).1)

def heights :=
  ((univ : Finset ι).filter fun i => tiny D < T.rounded.height i).image T.rounded.height

theorem classes_bound : T.heights.card + 1 ≤ D^5 := by
  let f := fun j : ℕ => tiny D * ratio D ^ j
  have sub : T.heights ⊆ (range (classes D + 1)).image f := by
    refine image_subset_iff.mpr fun i hi => ?_
    have ht := (mem_filter.mp hi).2
    let x := X.height i / scale D H
    change tiny D < nominal D x at ht
    change nominal D x ∈ _
    unfold nominal at ht ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at ht
      exact (ht.not_ge h).elim
    · exact mem_image.mpr ⟨index (tiny D) (ratio D) x (classes D),
        mem_range.mpr (Nat.lt_succ_of_le (index_le _ _ _ _)),rfl⟩
  have hh := ((card_le_card sub).trans card_image_le).trans (card_range _).le
  exact (Nat.succ_le_succ hh).trans (classes_le T.large)

end Trial
end DSA.Parameters
