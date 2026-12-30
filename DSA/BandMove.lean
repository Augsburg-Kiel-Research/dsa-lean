/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BandUnits
public import DSA.BandTotal

@[expose] public section

/-!
# Moving a band estimate from the representative to another slot

For any assignment of row draws the discrepancy costs at most ξ. By
averaging, the same bound holds for the sum of the row expectations.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t v : ℚ} {q : Ranked ι} {d s : ℕ}
    {V : Node ι} {u : ℤ}

theorem mean_move {f g : Score D} {a : ℚ}
    (h : ∀ c : RowId D → Raw D, (∑ r, f r (c r)) ≤ (∑ r, g r (c r)) + a) :
    (∑ r, mean (f r)) ≤ (∑ r, mean (g r)) + a := by
  have hp : (0 : ℚ) < Fintype.card (Raw D) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := sum_le_sum (s := univ) (fun x _ => h (fun _ => x))
  rw [sum_comm, sum_add_distrib, sum_comm (f := fun x r => g r x),
    sum_const,card_univ,nsmul_eq_mul] at hh
  simp only [mean, div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv,← div_eq_mul_inv]
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm a]
  exact hh

namespace Witness
variable (h : T.Witness y) (z : Coins ι D)

open scoped Classical in
theorem group_diff (hv : V ∈ T.copies d) (ht : t ∈ T.onUnit d V u)
    (ht' : v ∈ T.onUnit d V u) (he : T.bandPart d V u t = T.bandPart d V u v) (s : ℕ) :
    Time.width T.rankedInstance (h.groupAt t d s \ h.groupAt v d s) ≤ 1 / (base D : ℚ)^120 := by
  classical
  have hp := base_pos T.large
  have sub : h.groupAt t d s ⊆ T.inUnitJobs d V u := by
    intro q hq
    obtain ⟨hm,_,hd,_⟩ := h.group_mem.mp hq
    exact inUnitJobs_mem.mpr ⟨(T.ranked_iff.mp hm).1,hd,t,ht,hm⟩
  let A : Finset ℚ := {(T.clock t : ℚ),(T.clock v : ℚ)}
  refine partial_width T.rankedInstance (T.inUnitJobs d V u) _ (sdiff_subset.trans sub)
    (by positivity) (V := A) ?_ ?_ ?_
  · intro a ha b hb
    simp only [A,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | rfl | exact he | exact he.symm
  · intro q hq
    have hm := (h.group_mem.mp (mem_sdiff.mp hq).1).1
    exact ⟨_,mem_insert_self _ _,(T.ranked_instance_iff (T.ranked_iff.mp hm).1 (T.ranked_time hm)).mpr hm⟩
  · intro q hq
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
    obtain ⟨hm,hk,hd,hs⟩ := h.group_mem.mp hq
    refine ⟨(T.clock v : ℚ),by simp [A],fun ha => hn (h.group_mem.mpr ⟨?_,hk,hd,?_⟩)⟩
    · exact (T.ranked_instance_iff (T.ranked_iff.mp hm).1
        (timeRoot hv (onUnit_mem.mp ht').1)).mp ha
    · exact (sameUnit_draw y _ hv ht' ht hd.le).trans hs

theorem bandScore_eval (t : ℚ) (d s : ℕ) (c : RowId D → Raw D) :
    (∑ r, h.bandScore z t d s r (c r)) =
      ∑ q ∈ h.groupAt t d s, h.bandTerm z t q (c (h.homeId q.label)) := by
  rw [← sum_fiberwise (h.groupAt t d s) (fun q => h.homeId q.label)
    (fun q => h.bandTerm z t q (c (h.homeId q.label)))]
  exact sum_congr rfl fun r _ => sum_congr rfl fun _ hm => by rw [(mem_filter.mp hm).2]

theorem bandScore_move (hv : V ∈ T.copies d) (ht : t ∈ T.onUnit d V u)
    (ht' : v ∈ T.onUnit d V u) (he : T.bandPart d V u t = T.bandPart d V u v) (s : ℕ)
    (c : RowId D → Raw D) :
    (∑ r, h.bandScore z t d s r (c r)) ≤
      (∑ r, h.bandScore z v d s r (c r)) + 1 / (base D : ℚ)^120 := by
  classical
  rw [h.bandScore_eval,h.bandScore_eval]
  let A := h.groupAt t d s
  let B := h.groupAt v d s
  rw [← sum_inter_add_sum_sdiff A B]
  apply add_le_add
  · refine le_trans (b := ∑ q ∈ A ∩ B, h.bandTerm z v q (c (h.homeId q.label)))
      (le_of_eq (sum_congr rfl ?_)) (sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun q _ _ => (h.term_range z v q _).1))
    intro q hq
    have hd := (h.group_mem.mp (mem_inter.mp hq).1).2.2.1
    rw [bandTerm,bandTerm,beforeLevel,beforeLevel,hd,sameUnit_grid y z hv ht ht']
  · apply le_trans _ (h.group_diff hv ht ht' he s)
    apply sum_le_sum
    intro q _
    unfold bandTerm
    split
    · exact le_rfl
    · exact (T.rounded.pos _).le

theorem bandScore_at (hv : V ∈ T.copies d) (ht : t ∈ T.onUnit d V u)
    (ht' : v ∈ T.onUnit d V u) (he : T.bandPart d V u t = T.bandPart d V u v) (hs : s ≤ d)
    (hb : (∑ r, h.bandScore z v d s r (T.coinAt z v r s)) ≤
      (∑ r, mean (h.bandScore z v d s r)) + 1 / (base D : ℚ)^120) :
    (∑ r, h.bandScore z t d s r (T.coinAt z t r s)) ≤
      (∑ r, mean (h.bandScore z t d s r)) + allowance D := by
  have hh := h.bandScore_move z hv ht ht' he s (fun r => T.coinAt z v r s)
  have hc : (fun r => T.coinAt z t r s) = fun r => T.coinAt z v r s :=
    funext fun r => sameUnit_coin z r hv ht ht' hs
  have hm := mean_move (h.bandScore_move z hv ht' ht he.symm s)
  simp_rw [show ∀ r, T.coinAt z t r s = T.coinAt z v r s from fun r => congrFun hc r]
  unfold allowance
  simp only [div_eq_mul_inv] at hb hh hm ⊢
  linarith

end Witness
end DSA.Parameters.Trial
