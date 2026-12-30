/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutside
public import DSA.JoinPowerLaw

@[expose] public section

/-!
# Joining when the tall jobs share a slot

Round the outside height bound up to at least one, keeping it rational
and below the real threshold. This lets us use the logarithm of the
peak even if the actual outside heights are very small.
-/
namespace DSA.Join
open Finset Box.Algorithm

variable {ι κ : Type} [Fintype ι] [Fintype κ] {X : Instance ι} {Y : Instance κ} {f : ι → κ}

theorem Formed.tall {t : ℚ} {ξ : ℝ} (hf : Formed X Y f) (hK : 1 ≤ X.peak)
    (hξ : ξ ≤ 1) (ht : ∀ i, (X.peak:ℝ)^(1-ξ) < (Y.height i:ℝ) → Y.Active i t) :
    let K := X.peak
    (opt Y - opt X)^11 ≤ (10^28:ℝ)^11 *
      ((⌊K⌋₊.log2:ℝ)+1)^12 * (K:ℝ)^(11-3*ξ) := by
  classical
  let S := insert (1:ℚ) ((univ.filter (fun i => ¬Y.Active i t)).image Y.height)
  have he : 1 ∈ S := mem_insert_self ..
  let h := S.max' ⟨_,he⟩
  have hh : 1 ≤ h := le_max' S 1 he
  have hp := zero_lt_one.trans_le hh
  have hl : h ≤ Y.peak := by
    unfold h; apply Finset.max'_le; intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · rw [hf.peak]; exact hK
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact Y.height_le_peak i
  have hr : 1 ≤ (X.peak:ℝ) := by exact_mod_cast hK
  have hv : (h:ℝ) ≤ (X.peak:ℝ)^(1-ξ) := by
    rcases mem_insert.mp (max'_mem S ⟨_,he⟩) with hz|hz
    · change h = 1 at hz
      rw [hz,Rat.cast_one]
      exact Real.one_le_rpow hr (by linarith)
    obtain ⟨i,hi,hi'⟩ := mem_image.mp hz
    change Y.height i = h at hi'
    rw [← hi']
    exact le_of_not_gt (fun hm => (mem_filter.mp hi).2 (ht i hm))
  have hs : ∀ i, ¬Y.Active i t → Y.height i ≤ h := fun i hi =>
    le_max' S _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)))
  obtain ⟨ha,hb⟩ := Pivot.outside_height hp hl hs
  have hc := opt_le ha
  rw [hf.peak] at hc hb
  push_cast at hc
  have hz : opt Y - opt X ≤ ↑(10*Box.Fine.excess X.peak h) := by
    push_cast
    linarith [peak_le_opt X]
  have hw : level X.peak h ≤ ⌊X.peak⌋₊.log2 := by
    rw [level,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.floor_mono (div_le_self X.peak_nonneg hh))
  have hb' : (↑(10*Box.Fine.excess X.peak h):ℝ)^11 ≤
      (10^28:ℝ)^11 * (h:ℝ)^3 * ((level X.peak h:ℝ)+1)^12 * (X.peak:ℝ)^8 := by
    exact_mod_cast hb
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hf.monotone) hz 11).trans (hb'.trans ?_)
  have hk := zero_lt_one.trans_le hr
  have heq : (X.peak:ℝ)^(11-3*ξ) = ((X.peak:ℝ)^(1-ξ))^3 * (X.peak:ℝ)^8 := by
    rw [← Real.rpow_mul_natCast hk.le,← Real.rpow_natCast (X.peak:ℝ) 8,← Real.rpow_add hk]
    congr 1
    push_cast
    ring
  rw [heq,← mul_assoc]
  have hw' : (level X.peak h:ℝ) ≤ ⌊X.peak⌋₊.log2 := by exact_mod_cast hw
  rw [mul_right_comm _ ((h:ℝ)^3)]
  gcongr

end DSA.Join
