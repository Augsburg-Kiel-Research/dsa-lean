/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotCuts

@[expose] public section

namespace DSA.Project.Pivot

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}

variable {C : Finset ℚ} {A : Finset ι} {y : ι → ℝ} {H : ℝ} {T : Finset ℚ}

def hit (X : Instance ι) (T : Finset ℚ) (i : ι) := ∃ t ∈ T, X.Active i t

def target (X : Instance ι) (p : Params) (C : Finset ℚ) (k : ℕ) :=
  medium X p (ignored X p C) (part C) k

def missed (X : Instance ι) (A : Finset ι) (T : Finset ℚ) :=
  A.filter fun i => ¬hit X T i

def adequate (X : Instance ι) (A : Finset ι) (T : Finset ℚ) (b : ℚ) :=
  ∀ t, ∑ i ∈ X.live t ∩ missed X A T, X.height i ≤ b

def passes (X : Instance ι) (p : Params) (C : Finset ℚ) :=
  ∀ k, ∃ T : Finset ℚ, T.card ≤ p.q ∧ adequate X (target X p C k) T p.b

omit [Fintype ι] in
theorem hit_depth (hf : X.Fits y H) (h : ∀ i ∈ A, hit X T i) {q : ℕ}
    (hq : T.card ≤ q) : AddressDepth X y A q := by
  intro x
  let B := A.filter fun i => y i ≤ x ∧ x < y i + X.height i
  have hs : ((A.image (position X y)).filter fun I => I.1 ≤ x ∧ x < I.2) ⊆
      B.image (position X y) := by
    intro I hI
    obtain ⟨hm,hx⟩ := mem_filter.mp hI
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  apply (card_le_card hs).trans
  apply card_image_le.trans
  have hp (i : ι) : ∃ t, i ∈ B → t ∈ T ∧ X.Active i t := by
    by_cases hi : i ∈ B
    · obtain ⟨t,ht⟩ := h i (mem_filter.mp hi).1
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose f hf' using hp
  refine le_trans (card_le_card_of_injOn f (fun i hi => (hf' i hi).1) ?_) hq
  intro i hi j hj he
  by_contra hn
  obtain ⟨_,hi₁,hi₂⟩ := mem_filter.mp hi
  obtain ⟨_,hj₁,hj₂⟩ := mem_filter.mp hj
  have ht := (hf' i hi).2
  rw [he] at ht
  rcases hf.sep i j hn (X.meet_of_active ht (hf' j hj).2) with h'|h'
  · exact hi₂.not_ge (h'.trans hj₁)
  · exact hj₂.not_ge (h'.trans hi₁)

theorem partition (hc : light X p C) (h : passes X p C) (hf : X.Fits y H) :
    Nonempty (Partition X p y) := by
  unfold passes at h
  choose T hq ht using h
  let D := fun k => missed X (target X p C k) (T k)
  let B := ignored X p C ∪ univ.filter (fun i => i ∈ D (part C (X.start i)))
  have sub : ignored X p C ⊆ B := subset_union_left
  refine ⟨B,?_,?_,part C,monotone C,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨_,_,hi⟩ := mem_biUnion.mp hi
      exact (mem_filter.mp hi).2.1
    · exact (mem_medium.mp (mem_filter.mp (mem_filter.mp hi).2).1).2.2.1
  · intro t
    have hu : X.live t ∩ B ⊆ (X.live t ∩ ignored X p C) ∪ (X.live t ∩ D (part C t)) := by
      intro i hi
      obtain ⟨hl,hi⟩ := mem_inter.mp hi
      rcases mem_union.mp hi with hi|hi
      · exact mem_union_left _ (mem_inter.mpr ⟨hl,hi⟩)
      · have hd := (mem_filter.mp hi).2
        obtain ⟨hn,_,he,_⟩ := mem_medium.mp (mem_filter.mp hd).1
        rw [stays hn he (X.mem_live.mp hl)]
        exact mem_union_right _ (mem_inter.mpr ⟨hl,hd⟩)
    exact (sum_union_bound X _ _ _ hu).trans ((add_le_add (ignored_bound hc t)
      (ht (part C t) t)).trans (by linarith))
  · exact fun _ hi he _ h => stays (fun h => hi (sub h)) he h
  · intro k
    apply hit_depth hf _ (hq k)
    intro i hi
    obtain ⟨hn,hl,he,hk⟩ := mem_medium.mp hi
    by_contra h'
    apply hn
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    rw [hk]
    exact mem_filter.mpr ⟨mem_medium.mpr ⟨fun h => hn (sub h),hl,he,hk⟩,h'⟩

theorem global (T : Finset ℚ) (hq : T.card ≤ p.q)
    (ht : ∀ i, p.h < X.height i → X.height i ≤ p.η → hit X T i) :
    passes X p C := by
  intro k
  refine ⟨T,hq,fun t => ?_⟩
  have he : missed X (target X p C k) T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨_,hl,hu,_⟩ := mem_medium.mp hi
    exact hn (ht i hl hu)
  simpa [he] using p.bp.le

end
end DSA.Project.Pivot
