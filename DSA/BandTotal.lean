/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BandScore
public import DSA.ReserveImposedLoss

@[expose] public section

/-!
# Summing tested bands across all ranks and sources

The grouping is by rank and source, not by the number of grid cells
or the number of requests. The reserve tail controls the sum of the
expectations across these groups.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {q : Ranked ι}

def pairs (D : ℕ) := range (stages D) ×ˢ range (stages D)
def allowance (D : ℕ) := 3 / (base D : ℚ)^120

theorem allowance_le (hd : 1024 ≤ D) :
    ((pairs D).card : ℚ) * allowance D ≤ error D := by
  have hb := base_large hd
  have hs : (3 : ℚ) ≤ base D := by exact_mod_cast (show 3 ≤ base D by omega)
  have hp : (0 : ℚ) < base D := by linarith
  have he : (stages D : ℚ) ≤ base D := by
    exact_mod_cast (show stages D ≤ base D from
      (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6)))
  rw [pairs,card_product,card_range,Nat.cast_mul,allowance,error]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul he he (by positivity) hp.le)
    (by positivity : 0 ≤ 3 / (base D : ℚ)^120)).trans
  field_simp
  exact hs.trans (le_self_pow₀ (by linarith) (by decide))

namespace Witness
variable (h : T.Witness y) (z : Coins ι D)

def BandTests (t : ℚ) : Prop :=
  ∀ d < stages D, ∀ s < stages D,
    (∑ r, h.bandScore z t d s r (T.coinAt z t r s)) ≤
      (∑ r, mean (h.bandScore z t d s r)) + allowance D

theorem sum_groups (t : ℚ) (f : Ranked ι → ℚ) :
    (∑ p ∈ pairs D, ∑ q ∈ h.groupAt t p.1 p.2, f q) = ∑ q ∈ h.eligibleAt t, f q := by
  apply sum_fiberwise_of_maps_to (g := h.bucket t)
  intro q hq
  have hd := (ranked_valid (mem_filter.mp hq).1).1.1
  exact mem_product.mpr ⟨mem_range.mpr hd,
    mem_range.mpr ((T.lastDraw_le y t _ _).trans_lt hd)⟩

theorem fresh_budget (ht : t ∈ T.root.times)
    (he : h.Estimates (T.blank y) h.kept (T.route y z t)) (hb : h.BandTests z t) :
    ∑ q ∈ h.eligibleAt t, h.testValue z t q ≤ 32 / (D : ℚ) + error D := by
  have one (p : ℕ × ℕ) (hp : p ∈ pairs D) :
      ∑ q ∈ h.groupAt t p.1 p.2, h.testValue z t q ≤
        (∑ q ∈ h.groupAt t p.1 p.2, rate (h.beforeLevel z t q) * T.rounded.height q.label) +
          allowance D := by
    obtain ⟨hd,hs⟩ := mem_product.mp hp
    rw [← h.bandScore_sum]
    exact (hb _ (mem_range.mp hd) _ (mem_range.mp hs)).trans
      (add_le_add_left (h.bandScore_mean z t _ _) _)
  have hh := sum_le_sum one
  rw [h.sum_groups,sum_add_distrib,h.sum_groups,sum_const,nsmul_eq_mul] at hh
  have hd : (0 : ℚ) < D := by exact_mod_cast (show 0 < D by have := T.large; omega)
  apply hh.trans
  refine add_le_add ?_ (allowance_le T.large)
  apply le_trans _ (le_trans (h.band_expectation z ht he) ?_)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun q _ _ => mul_nonneg (rate_pos _).le (T.rounded.pos _).le
  · rw [div_le_div_iff₀ (by positivity) hd]
    linarith

set_option maxHeartbeats 300000 in
theorem all_bands (ht : t ∈ T.root.times)
    (he : h.Estimates (T.blank y) h.kept (T.route y z t)) (hb : h.BandTests z t) :
    T.BandsBounded y (finalGrid T y z t) (h.remaining z t) := by
  classical
  intro P hp hband
  have hi (Q : Finset (Ranked ι)) (hq : Q ⊆ h.remaining z t)
      (ha : ∀ q ∈ Q, T.FrozenBand y (T.gridState y z t (q.depth+1)) q.label) :
      ∑ q ∈ Q, T.rounded.height q.label ≤ (stages D : ℚ) * error D ^ 2 := by
    refine (h.imposed_loss z Q hq ?_).trans (le_mul_of_one_le_left (sq_nonneg _) ?_)
    · intro q hm
      obtain ⟨i,_,hf,hx⟩ := ha q hm
      exact ⟨i,hf.1,hf.2,hx⟩
    · exact_mod_cast (show 1 ≤ stages D from stages_pos T.large)
  let imposed (q : Ranked ι) := T.FrozenBand y (T.gridState y z t (q.depth+1)) q.label
  rw [← sum_filter_add_sum_filter_not P imposed,bandLimit,add_comm (_ + error D) _]
  refine add_le_add (hi _ ((filter_subset _ _).trans hp) (fun _ hm => (mem_filter.mp hm).2)) ?_
  have sub : P ⊆ h.eligibleAt t := by
    intro q hq
    obtain ⟨hm,hk⟩ := mem_filter.mp (hp hq)
    exact mem_filter.mpr ⟨(mem_staying.mp hm).1,hk⟩
  apply le_trans _ (h.fresh_budget z ht he hb)
  refine le_trans (b := ∑ q ∈ P.filter (fun q => ¬imposed q), h.testValue z t q)
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sub)
      (fun q _ _ => (h.term_range z t q _).1))
  intro q hq
  obtain ⟨hm,hn⟩ := mem_filter.mp hq
  obtain ⟨hq,hk⟩ := mem_filter.mp (sub hm)
  exact (ite_eq_left (h.gate z hq hk (hband q hm) hn)).symm.le

end Witness
end DSA.Parameters.Trial
