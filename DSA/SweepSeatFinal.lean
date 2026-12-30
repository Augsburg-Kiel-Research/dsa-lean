/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatObjects
public import DSA.BoxCompress

@[expose] public section

/-!
# Integral choices on the complete family

At each slot the original large reservations remain in place. Every
nonoverflow flexible location has a witness in the ranked comparison,
so all pairs involving large requests stay compatible.
-/
namespace DSA.Parameters.Trial
open Finset Reserve.Scales DSA.Time DSA.Sweep.Seats DSA.Address

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} [Fintype γ] {g : Ranked ι → Choice D} {a x : ι → Choice D}
    {f : γ → Dest D} {Y : Instance γ}

theorem GridPlacement.eligible_objects (h : T.GridPlacement g a)
    (hy : ∀ b, Y.height b = tau D ^ 18) (hf : T.Located g Y x f) :
    ∀ j, legal ((T.objects Y).height j) (T.location a x f j) := by
  rintro (i|i|b)
  · exact h.large i ((T.mem_largeJobs i).mp i.property)
  · exact hf.eligible i i.property
  · change legal (Y.height b) (shared D (f b))
    rw [hy]
    exact box_choice T.large _

theorem GridPlacement.compatible_objects (h : T.GridPlacement g a)
    (hf : T.Located g Y x f) {t : ℚ} (ht : t ∈ T.root.times) :
    ∀ i j, i ≠ j → (T.objects Y).Active i t → (T.objects Y).Active j t →
      ok (T.location a x f i) (T.location a x f j) := by
  have large (i : ↥T.largeJobs) := (T.mem_largeJobs i).mp i.property
  have present (i : ↥(T.individuals T.root)) (ha : T.rounded.Active i t) :
      i.val ∈ active T.rounded (T.individuals T.root) t := mem_filter.mpr ⟨i.property,ha⟩
  have li (i : ↥T.largeJobs) (j : ↥(T.individuals T.root))
      (hi : X.Active i t) (hj : X.Active j t) : ok (a i) (x j) :=
    h.large_supplied ht (large i) hi (hf.individual_trace t ht _ (present j hj))
  have lb (i : ↥T.largeJobs) (b : γ) (hi : X.Active i t) (hb : Y.Active b t) :
      ok (a i) (shared D (f b)) :=
    h.large_supplied ht (large i) hi (hf.box_trace t ht b hb)
  rintro (i|i|i) (j|j|j) hn hi hj
  · exact h.large_pair t ht i (large i) j (large j)
      (fun he => hn (congrArg Sum.inl (Subtype.ext he))) hi hj
  · exact li i j hi hj
  · exact lb i j hi hj
  · exact ok_symm (li j i hj hi)
  · exact hf.pair t ht _ (present i hi) _ (present j hj)
      (fun he => hn (congrArg Sum.inr (congrArg Sum.inl (Subtype.ext he))))
  · exact (hf.mixed t ht _ (present i hi) j hj).1
  · exact ok_symm (lb j i hj hi)
  · exact (hf.mixed t ht _ (present j hj) i hi).2
  · exact hf.boxes t ht i hi j hj

theorem GridPlacement.load_objects (h : T.GridPlacement g a)
    (hy : ∀ b, Y.height b = tau D ^ 18) (hf : T.Located g Y x f)
    {t : ℚ} (ht : t ∈ T.root.times) (c : Shared D) :
    ∑ i ∈ (T.objects Y).live t,
      (if T.location a x f i = .inl c then (T.objects Y).height i else 0) ≤ budget c := by
  let d := number D c
  have hd : shared D d = .inl c := congrArg Sum.inl ((number D).symm_apply_apply c)
  have he : (number D).symm d = c := (number D).symm_apply_apply c
  have hc := ranked_limit T.large d (show
      (∑ q ∈ T.rankedAt T.root t, if g q = shared D d then T.rounded.height q.label else 0)
      ≤ rankedLimit ((number D).symm d) from by
    rw [he,hd]
    exact h.ranked_budget t ht c)
  rw [he] at hc
  refine le_trans (le_of_eq ?_) ((hf.budget t ht d).trans hc)
  rw [Instance.live, sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hl : ∑ i : ↥T.largeJobs, (if (T.objects Y).Active (.inl i) t then
      (if T.location a x f (.inl i) = .inl c then (T.objects Y).height (.inl i) else 0) else 0)
      = 0 := by
    apply sum_eq_zero
    intro i _
    have hn : T.location a x f (.inl i) ≠ .inl c :=
      h.explicit i ((T.mem_largeJobs i).mp i.property) c
    simp [hn]
  rw [hl,zero_add]
  congr 1
  · rw [active,sum_filter,Finset.sum_subtype (T.individuals T.root) (fun _ => Iff.rfl),hd]
    rfl
  · unfold Box.Availability.load
    apply sum_congr rfl
    intro b _
    change (if Y.Active b t then (if shared D (f b) = .inl c then Y.height b else 0) else 0) = _
    simp only [← hd,(shared D).injective.eq_iff,hy]

theorem object_starts (hc : Box.Compressed (T.tinyFamily T.root) (tau D) univ Y) :
    ∀ i, (T.objects Y).start i ∈ T.root.times := by
  rintro (i|i|b)
  · exact X.start_elementary i
  · exact X.start_elementary i
  · obtain ⟨i,_,he⟩ := hc.starts b
    change Y.start b ∈ T.root.times
    rw [he]
    exact X.start_elementary i

theorem GridPlacement.located (h : T.GridPlacement g a)
    (hc : Box.Compressed (T.tinyFamily T.root) (tau D) univ Y) :
    ∃ x f, T.Located g Y x f := by
  classical
  refine h.placement.group_transfer
    (cost := fun _ => 10*Fintype.card (Shared D)*tau D)
    T.root_starts (shared_tiny T.large) (ok_cell D) ?_ (pow_pos (tau_pos T.large) 18) hc.height
  intro L v ha ho
  simpa only [Fintype.card_fin] using hc.transfer_all ha ho

end DSA.Parameters.Trial
