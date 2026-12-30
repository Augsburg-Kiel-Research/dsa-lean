/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BandTail

@[expose] public section

/-!
# Row tests for the bands of the new draws

At a fixed slot group the active requests passing both boundary tests
by rank and source. Each row contributes at most its width. The test
includes even those requests which later transfer through a gap.
-/

namespace DSA.Parameters.Trial.Witness
open Address Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} (h : T.Witness y) (z : Coins ι D)
    {t : ℚ} {q : Ranked ι} {d s : ℕ}

noncomputable def eligibleAt (t : ℚ) := (T.rankedAt T.root t).filter fun q => h.kept q
noncomputable def bucket (t : ℚ) (q : Ranked ι) := (q.depth,h.sourceAt t q)
noncomputable def groupAt (t : ℚ) (d s : ℕ) :=
  (h.eligibleAt t).filter fun q => h.bucket t q = (d,s)

theorem group_mem : q ∈ h.groupAt t d s ↔
    q ∈ T.rankedAt T.root t ∧ h.kept q ∧ q.depth = d ∧ h.sourceAt t q = s := by
  simp [groupAt,eligibleAt,bucket,and_assoc]

noncomputable def bandTerm (t : ℚ) (q : Ranked ι) (v : Raw D) : ℚ :=
  if T.forbidden q.label (Draw.draw v (h.beforeLevel z t q)) then T.rounded.height q.label else 0

noncomputable def bandScore (t : ℚ) (d s : ℕ) : Score D :=
  fun r v => ∑ q ∈ (h.groupAt t d s).filter (fun q => h.homeId q.label = r), h.bandTerm z t q v

theorem term_range (t : ℚ) (q : Ranked ι) (v : Raw D) :
    0 ≤ h.bandTerm z t q v ∧ h.bandTerm z t q v ≤ T.envelopes.height q.label := by
  unfold bandTerm
  split
  · exact ⟨(T.rounded.pos _).le,le_mul_of_one_le_left (T.rounded.pos _).le (enlargement_ge D)⟩
  · exact ⟨le_rfl,(T.envelopes.pos _).le⟩

theorem bandScore_valid (t : ℚ) (d s : ℕ) : ValidScore (h.bandScore z t d s) := by
  intro r v
  refine ⟨sum_nonneg fun q _ => (h.term_range z t q v).1,?_⟩
  apply (sum_le_sum fun q _ => (h.term_range z t q v).2).trans
  change _ ≤ 1 / (((base D)^400 : ℕ) : ℚ)
  rw [Nat.cast_pow]
  refine h.row_load _ (t := t) (fun q hm => (h.group_mem.mp (mem_filter.mp hm).1).1)
    (r := r.val) ?_ ?_
  · intro q hm
    rw [← (mem_filter.mp hm).2,homeId,h.home_index]
  · intro q hm
    exact ((h.kept_spec q).mp (h.group_mem.mp (mem_filter.mp hm).1).2.1).1

theorem score_prior {z z' : Coins ι D} (he : Before s z z') (t : ℚ) (d : ℕ) :
    h.bandScore z t d s = h.bandScore z' t d s := by
  funext r v
  apply sum_congr rfl
  intro q hq
  obtain ⟨_,hk,_,hs⟩ := h.group_mem.mp (mem_filter.mp hq).1
  rw [bandTerm,bandTerm,h.level_known hk (by rw [hs]; exact he : Before (h.sourceAt t q) z z')]

theorem term_mean (t : ℚ) (q : Ranked ι) :
    mean (h.bandTerm z t q) ≤ rate (h.beforeLevel z t q) * T.rounded.height q.label := by
  have he : h.bandTerm z t q = fun v => T.rounded.height q.label *
      (if T.forbidden q.label (Draw.draw v (h.beforeLevel z t q)) then (1:ℚ) else 0) := by
    funext v
    simp [bandTerm,mul_ite]
  rw [he,mean_scale,mul_comm (rate _)]
  exact mul_le_mul_of_nonneg_left (Draw.band_le _ _ (T.forbidden_unique _)) (T.rounded.pos _).le

theorem bandScore_mean (t : ℚ) (d s : ℕ) :
    (∑ r, mean (h.bandScore z t d s r)) ≤
      ∑ q ∈ h.groupAt t d s, rate (h.beforeLevel z t q) * T.rounded.height q.label := by
  calc
    _ = ∑ r, ∑ q ∈ (h.groupAt t d s).filter (fun q => h.homeId q.label = r),
        mean (h.bandTerm z t q) := by
      refine sum_congr rfl fun r _ => ?_
      simp only [mean,bandScore]
      rw [sum_comm]
      simp only [div_eq_mul_inv, sum_mul]
    _ = ∑ q ∈ h.groupAt t d s, mean (h.bandTerm z t q) :=
      sum_fiberwise (h.groupAt t d s) (fun q => h.homeId q.label) (fun q => mean (h.bandTerm z t q))
    _ ≤ _ := sum_le_sum fun q _ => h.term_mean z t q

noncomputable def testValue (t : ℚ) (q : Ranked ι) :=
  h.bandTerm z t q (T.coinAt z t (h.homeId q.label) (h.sourceAt t q))

theorem bandScore_sum (t : ℚ) (d s : ℕ) :
    (∑ r, h.bandScore z t d s r (T.coinAt z t r s)) =
      ∑ q ∈ h.groupAt t d s, h.testValue z t q := by
  rw [← sum_fiberwise (h.groupAt t d s) (fun q => h.homeId q.label) (h.testValue z t)]
  refine sum_congr rfl fun r _ => sum_congr rfl ?_
  intro q hq
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  rw [testValue,he,(h.group_mem.mp hm).2.2.2]

end DSA.Parameters.Trial.Witness
