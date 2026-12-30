/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatObjects
public import DSA.BoxCompress
public import DSA.SweepRecover

@[expose] public section

/-!
# Grouping and recovering a normalized trial

Large and individual flexible objects have one member at offset zero.
Tiny requests inherit the internal layout of their boxes. Expansion
rescales both the objects and their internal offsets into input units.
-/

namespace DSA.Parameters.Trial
open Finset Box

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H)

theorem tau_small (hd : 1024 ≤ D) : tau D ≤ 1 / 1000 := by
  have he : error D ≤ 1/1000 :=
    (error_le hd).trans (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 1000 ≤ D by omega)))
  linarith [tau_le hd]

theorem tiny_peak : (T.tinyFamily T.root).peak ≤ 1 := by
  apply Instance.peak_le
  intro t
  rw [load_eq]
  exact (T.tiny_load T.root T.rounded.height t).le.trans
    ((Ordinary.here_le T.rounded (T.tinyJobs T.root) t).trans T.rounded_peak)

theorem compress_tiny :
    ∃ (γ : Type) (_ : Fintype γ) (Y : Instance γ),
      Compressed (T.tinyFamily T.root) (tau D) univ Y := by
  apply compress (tau_pos T.large) (tau_small T.large) T.tiny_peak
  intro i _
  have he : tiny D = tau D ^ 40 := by simp [tiny,tinyDen,tau]
  exact (mem_filter.mp i.property).2.trans he.le

/-- Labels before any request is replaced by a box. -/
abbrev Member := T.Object ↥(T.tinyJobs T.root)

def source : T.Member → ι :=
  Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)

theorem source_onto (i : ι) : ∃ k, T.source k = i := by
  by_cases hi : i ∈ T.root.jobs
  · by_cases hh : T.rounded.height i ≤ tiny D
    · exact ⟨.inr (.inr ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩),rfl⟩
    · exact ⟨.inr (.inl ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩),rfl⟩
  · exact ⟨.inl ⟨i,(T.mem_largeJobs i).mpr hi⟩,rfl⟩

variable [Fintype γ] {Y : Instance γ}

theorem objects_expansion (hc : Compressed (T.tinyFamily T.root) (tau D) univ Y) :
    ∃ owner offset, Sweep.Expansion X (T.objects Y) (scale D H * (1+tau D)) owner offset := by
  obtain ⟨l⟩ := hc.layout
  let tag := fun i : ↥(T.tinyJobs T.root) => (⟨i,mem_univ i⟩ : ↥(univ : Finset ↥(T.tinyJobs T.root)))
  let host : T.Member → T.Object γ := Sum.map id (Sum.map id (fun i => l.host (tag i)))
  let y : T.Member → ℚ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun i => l.offset (tag i)))
  have ht := tau_pos T.large
  have hs := T.scale_pos
  have same (i : ι) : 0 ≤ (0:ℚ) ∧ 0 + T.rounded.height i ≤ (1+tau D)*T.rounded.height i :=
    ⟨le_rfl,by rw [zero_add]; exact le_mul_of_one_le_left (T.rounded.pos i).le (by linarith)⟩
  have within : ∀ k, 0 ≤ y k ∧ y k + T.rounded.height (T.source k) ≤
      (1+tau D)*(T.objects Y).height (host k) := by
    rintro (i|i|i)
    · exact same i
    · exact same i
    · exact l.within (tag i)
  have covers : ∀ k t, X.Active (T.source k) t → (T.objects Y).Active (host k) t := by
    rintro (i|i|i) t h
    · exact h
    · exact h
    · exact l.lifetime (tag i) t h
  have sep : ∀ k q, T.source k ≠ T.source q → X.Meet (T.source k) (T.source q) →
      host k = host q → y k + T.rounded.height (T.source k) ≤ y q ∨
      y q + T.rounded.height (T.source q) ≤ y k := by
    rintro (i|i|i) (j|j|j) hn hm he <;> simp only [host,Sum.map_inl,Sum.map_inr,id_eq,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at he
    · exact (hn (congrArg (fun x : ↥T.largeJobs => x.val) he)).elim
    · exact (hn (congrArg (fun x : ↥(T.individuals T.root) => x.val) he)).elim
    · exact l.sep (tag i) (tag j) (fun h => hn (congrArg
        (fun x : ↥(univ : Finset ↥(T.tinyJobs T.root)) => x.val.val) h)) hm he
  choose f hf using T.source_onto
  have cost (i : ι) : X.height i ≤ scale D H * T.rounded.height i := by
    rw [mul_comm]
    exact (div_le_iff₀ hs).mp (T.nominal_bounds i).1
  refine ⟨fun i => host (f i),fun i => scale D H * y (f i),⟨by positivity,?_,?_,?_⟩⟩
  · intro i t ha
    exact covers (f i) t (by rwa [hf])
  · intro i
    obtain ⟨hb,hu⟩ := within (f i)
    rw [hf] at hu
    refine ⟨mul_nonneg hs.le hb,?_⟩
    rw [mul_assoc]
    exact (add_le_add_right (cost i) _).trans
      (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hu hs.le)
  · intro i j hn hm he
    have hh := sep (f i) (f j) (by rwa [hf,hf]) (by rwa [hf,hf]) he
    rw [hf,hf] at hh
    rcases hh with h | h
    · left
      exact (add_le_add_right (cost i) _).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hs.le)
    · right
      exact (add_le_add_right (cost j) _).trans
        (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h hs.le)

theorem large_filter : T.largeJobs = univ.filter (fun i =>
    ¬ T.rounded.height i < Reserve.Scales.band (base D) 0) := by
  simp [largeJobs]

theorem objects_count (hc : Compressed (T.tinyFamily T.root) (tau D) univ Y) :
    Fintype.card (T.Object γ) ≤ Fintype.card ι := by
  have ht := hc.count
  rw [card_univ,Fintype.card_coe] at ht
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_left ht _) _)
  rw [add_comm (T.individuals _).card,tinyJobs,individuals,card_filter_add_card_filter_not,
    add_comm,large_filter,root,card_filter_add_card_filter_not,card_univ]

theorem objects_load (hc : Compressed (T.tinyFamily T.root) (tau D) univ Y) (t : ℚ) :
    (T.objects Y).load t ≤ T.rounded.load t + 6*tau D := by
  have ht := hc.total t
  change Y.load t ≤ (T.tinyFamily T.root).load t + 6*tau D at ht
  rw [objects,combine_total,combine_total]
  apply le_trans (add_le_add_right (add_le_add_right ht _) _)
  rw [← add_assoc,← add_assoc]
  apply le_of_eq
  congr 1
  let w := fun i => if T.rounded.Active i t then T.rounded.height i else 0
  have h (s : Finset ι) : (Ordinary.restrictTo T.rounded s).load t = ∑ i ∈ s, w i := by
    rw [load_eq]
    have he := Ordinary.restrict_load T.rounded s T.rounded.height t
    rw [here,sum_filter] at he
    exact he
  rw [add_assoc]
  change _ + (_ + (Ordinary.restrictTo T.rounded (T.tinyJobs T.root)).load t) = _
  rw [h,h,h,add_comm (∑ i ∈ T.individuals _, w i),tinyJobs,individuals,
    sum_filter_add_sum_filter_not,add_comm,large_filter,root,sum_filter_add_sum_filter_not,load_eq]
  rfl

theorem objects_min (hc : Compressed (T.tinyFamily T.root) (tau D) univ Y) :
    ∀ i, tiny D ≤ (T.objects Y).height i := by
  rintro (i|i|i)
  · exact (tiny_box T.large).trans ((below_coarse T.large).le.trans (mem_filter.mp i.property).2)
  · exact (not_le.mp (mem_filter.mp i.property).2).le
  · exact (tiny_box T.large).trans (hc.height i).ge

theorem objects_live (hc : Compressed (T.tinyFamily T.root) (tau D) univ Y) (t : ℚ) :
    ((T.objects Y).live t).card ≤ 2*tinyDen D (base D) := by
  have ht := tau_small T.large
  have h : (tiny D)*((T.objects Y).live t).card ≤ 2 := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (fun i _ => T.objects_min hc i)).trans
    apply (T.objects_load hc t).trans
    linarith [(T.rounded.load_le_peak t).trans T.rounded_peak]
  have hp : (0 : ℚ) < tinyDen D (base D) :=
    by have hh := precision_pos D (scale_pos_base T.large); unfold tinyDen; positivity
  rw [tiny,one_div,inv_mul_eq_div,div_le_iff₀ hp] at h
  exact_mod_cast h

end DSA.Parameters.Trial
