/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxIntervals

@[expose] public section

/-!
# Ordinary groups across the recursion

The groups partition all labels not assigned to the auxiliary construction.
An active group contributes at most one short box, and the total height
of its inactive members is charged to the mixed endpoint bucket.
-/

namespace DSA.Box.Ordinary

open Finset Auxiliary

variable {ι : Type} [DecidableEq ι] (X : Instance ι) (τ : ℚ)

def present (G : Finset (Finset ι)) (t : ℚ) :=
  G.filter fun C => ∃ j ∈ C, X.Active j t

def absent (G : Finset (Finset ι)) (t : ℚ) :=
  (present X G t).biUnion fun C => C.filter fun i => ¬ X.Active i t

structure Family (J S : Finset ι) (G : Finset (Finset ι)) : Prop where
  subset : S ⊆ J
  partition : G.biUnion id = J \ S
  unique : ∀ C ∈ G, ∀ U ∈ G, ∀ i ∈ C, i ∈ U → C = U
  nonempty : ∀ C ∈ G, C.Nonempty
  pivot : ∀ C ∈ G, ∃ t, ∀ i ∈ C, X.Active i t
  missed : ∀ t, ∑ i ∈ absent X G t, X.height i ≤ 2*τ^3 * ∑ i ∈ here X J t, X.height i
  count : ∀ t, ((present X G t).card : ℚ) * τ^18 ≤ 4*τ^3 * ∑ i ∈ here X J t, X.height i

variable {X τ} {J K S T : Finset ι} {G H : Finset (Finset ι)}

theorem Family.mem (h : Family X τ J S G) {C : Finset ι} (hc : C ∈ G)
    {i : ι} (hi : i ∈ C) : i ∈ J \ S := by
  rw [← h.partition]
  exact mem_biUnion.mpr ⟨C,hc,hi⟩

theorem Family.join (h : Family X τ J S G) (h' : Family X τ K T H) (hd : Disjoint J K) :
    Family X τ (J ∪ K) (S ∪ T) (G ∪ H) := by
  have he (t : ℚ) : (∑ i ∈ here X (J ∪ K) t, X.height i) =
      (∑ i ∈ here X J t, X.height i) + ∑ i ∈ here X K t, X.height i := by
    unfold here
    rw [filter_union,sum_union (hd.mono (filter_subset _ _) (filter_subset _ _))]
  refine ⟨union_subset_union h.subset h'.subset,?_,?_,?_,?_,?_,?_⟩
  · rw [union_biUnion,h.partition,h'.partition]
    ext i
    have h₁ : i ∈ S → i ∈ J := fun hi => h.subset hi
    have h₂ : i ∈ T → i ∈ K := fun hi => h'.subset hi
    have h₃ : i ∈ J → i ∈ K → False := fun hj hk => disjoint_left.mp hd hj hk
    simp only [mem_union,mem_sdiff]
    tauto
  · intro C hc U hu i hi hi'
    rcases mem_union.mp hc with hc|hc <;> rcases mem_union.mp hu with hu|hu
    · exact h.unique C hc U hu i hi hi'
    · exact False.elim (disjoint_left.mp hd (mem_sdiff.mp (h.mem hc hi)).1
        (mem_sdiff.mp (h'.mem hu hi')).1)
    · exact False.elim (disjoint_left.mp hd (mem_sdiff.mp (h.mem hu hi')).1
        (mem_sdiff.mp (h'.mem hc hi)).1)
    · exact h'.unique C hc U hu i hi hi'
  · intro C hc
    exact (mem_union.mp hc).elim (h.nonempty C) (h'.nonempty C)
  · intro C hc
    exact (mem_union.mp hc).elim (h.pivot C) (h'.pivot C)
  · intro t
    rw [he,mul_add]
    have heq : absent X (G ∪ H) t = absent X G t ∪ absent X H t := by
      unfold absent present
      rw [filter_union,union_biUnion]
    rw [heq]
    apply le_trans _ (add_le_add (h.missed t) (h'.missed t))
    have hn : 0 ≤ ∑ i ∈ absent X G t ∩ absent X H t, X.height i :=
      sum_nonneg fun i _ => (X.pos i).le
    linarith [sum_union_inter (s₁ := absent X G t) (s₂ := absent X H t) (f := X.height)]
  · intro t
    rw [he,mul_add]
    have heq : present X (G ∪ H) t = present X G t ∪ present X H t := filter_union _ _ _
    rw [heq]
    apply le_trans _ (add_le_add (h.count t) (h'.count t))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le _ _) (by positivity)

theorem Family.single (ht : 0 < τ) (h1 : τ ≤ 1) (r : Ranks X J)
    {m : ℚ} (hm : ∀ i ∈ J, X.Active i m) (hj : ∑ i ∈ J, X.height i ≤ 1)
    (hh : ∀ i ∈ J, X.height i ≤ τ^40) :
    ∃ G, Family X τ J (r.residual (τ^3)) G := by
  let A := r.ordinary (τ^3)
  let code := r.index (τ^6)
  let group := fun g => A.filter (fun i => code i = g)
  let G := (A.image code).image group
  have mem (C : Finset ι) (hc : C ∈ G) : ∃ i ∈ A, group (code i) = C := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact ⟨i,hi,rfl⟩
  have hsub {C : Finset ι} (hc : C ∈ G) : C ⊆ A := by
    obtain ⟨i,hi,rfl⟩ := mem C hc
    exact filter_subset _ _
  have hor (C : Finset ι) (hc : C ∈ G) (i : ι) (hi : i ∈ C) : C = group (code i) := by
    obtain ⟨j,hj,rfl⟩ := mem C hc
    rw [(mem_filter.mp hi).2]
  refine ⟨G,⟨filter_subset _ _,?_,?_,?_,?_,?_,?_⟩⟩
  · have he : G.biUnion id = A := by
      ext i
      rw [mem_biUnion]
      constructor
      · rintro ⟨C,hc,hi⟩
        exact hsub hc hi
      · intro hi
        exact ⟨group (code i),mem_image_of_mem _ (mem_image_of_mem _ hi),mem_filter.mpr ⟨hi,rfl⟩⟩
    rw [he]
    ext i
    simp [A,Ranks.ordinary,Ranks.residual]
    tauto
  · intro C hc U hu i hi hi'
    exact (hor C hc i hi).trans (hor U hu i hi').symm
  · intro C hc
    obtain ⟨i,hi,rfl⟩ := mem C hc
    exact ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  · exact fun C hc => ⟨m,fun i hi => hm i (mem_filter.mp (hsub hc hi)).1⟩
  · intro t
    apply le_trans _ (r.estimates ht h1 hm hj hh t).1
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (X.pos i).le)
    intro i hi
    obtain ⟨C,hc,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hc,j,hj',ha⟩ := mem_filter.mp hc
    obtain ⟨hi,hna⟩ := mem_filter.mp hi
    have he : code j = code i := (mem_filter.mp (hor C hc i hi ▸ hj' : j ∈ group (code i))).2
    exact mem_filter.mpr ⟨hsub hc hi,mem_image.mpr
      ⟨j,mem_filter.mpr ⟨hsub hc hj',ha⟩,he⟩,hna⟩
  · intro t
    have hinc : present X G t ⊆ (r.present (τ^3) (τ^6) t).image group := by
      intro C hc
      obtain ⟨hc,i,hi,ha⟩ := mem_filter.mp hc
      exact mem_image.mpr ⟨code i,mem_image.mpr
        ⟨i,mem_filter.mpr ⟨hsub hc hi,ha⟩,rfl⟩,(hor C hc i hi).symm⟩
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_card hinc).trans card_image_le)) (by positivity)).trans (r.estimates ht h1 hm hj hh t).2

variable [Fintype ι]

omit [DecidableEq ι] in
theorem here_le (X : Instance ι) (I : Finset ι) (t : ℚ) :
    ∑ i ∈ here X I t, X.height i ≤ X.peak :=
  (sum_le_sum_of_subset_of_nonneg
    (show here X I t ⊆ X.live t from fun _ hi => X.mem_live.mpr (mem_filter.mp hi).2)
    (fun i _ _ => (X.pos i).le)).trans (X.load_le_peak t)

theorem families (ht : 0 < τ) (h1 : τ ≤ 1) (hpeak : X.peak ≤ 1)
    (hc : Cohorts X τ J S) (hh : ∀ i ∈ J, X.height i ≤ τ^40) :
    ∃ G, Family X τ J S G := by
  induction hc with
  | empty => exact ⟨∅,by constructor <;> simp [here,present,absent]⟩
  | @single J r m hm =>
    have he : here X J m = J := filter_true_of_mem hm
    have hu := here_le X J m
    rw [he] at hu
    exact Family.single ht h1 r hm (hu.trans hpeak) hh
  | join hd _ _ ih ih' =>
    obtain ⟨G,hG⟩ := ih (fun i hi => hh _ (mem_union_left _ hi))
    obtain ⟨H,hH⟩ := ih' (fun i hi => hh _ (mem_union_right _ hi))
    exact ⟨_,hG.join hH hd⟩

theorem Family.bounds (h : Family X τ J S G) (ht : 0 < τ) (hpeak : X.peak ≤ 1) (t : ℚ) :
    (∑ i ∈ absent X G t, X.height i) ≤ 2*τ^3 ∧
    ((present X G t).card : ℚ) * τ^18 ≤ 4*τ^3 := by
  have hv := (here_le X J t).trans hpeak
  exact ⟨(h.missed t).trans (mul_le_of_le_one_right (by positivity) hv),
    (h.count t).trans (mul_le_of_le_one_right (by positivity) hv)⟩

end DSA.Box.Ordinary
