/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePath

@[expose] public section

/-!
# Avoiding boundaries of earlier binary-run choices

A longer interval touching a block contains a block endpoint. Within the
block each earlier selection can partially cover at most two disjoint
pairs of runs. A family of more than 4s disjoint pairs therefore contains
one on which all earlier decisions are constant.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

def Interval (T A : Finset ℚ) : Prop :=
  A ⊆ T ∧ ∀ x ∈ A, ∀ z ∈ A, ∀ y ∈ T, x ≤ y → y ≤ z → y ∈ A

def ends (A : Finset ℚ) : Finset ℚ :=
  if h : A.Nonempty then {A.min' h,A.max' h} else ∅

theorem ends_size (A : Finset ℚ) : (ends A).card ≤ 2 := by
  unfold ends
  split
  · exact (card_insert_le _ _).trans (by simp)
  · simp

theorem ends_sub (A : Finset ℚ) : ends A ⊆ A := by
  unfold ends
  split
  · rename_i h
    exact insert_subset (min'_mem _ _) (singleton_subset_iff.mpr (max'_mem _ h))
  · exact empty_subset _

variable {T A B : Finset ℚ}

theorem contained (ha : Interval T A) (hb : Interval T B)
    (ht : (A ∩ B).Nonempty) (he : Disjoint (ends A) B) :
    B ⊂ A := by
  obtain ⟨x,hx⟩ := ht
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  have hn : A.Nonempty := ⟨x,hx⟩
  rw [ends,dite_eq_left hn] at he
  have hl : A.min' hn ∉ B := disjoint_left.mp he (by simp)
  have hu : A.max' hn ∉ B := disjoint_left.mp he (by simp)
  refine ⟨?_,fun h => hl (h (min'_mem _ _))⟩
  intro y hy
  exact ha.2 _ (min'_mem _ _) _ (max'_mem _ _) y (hb.1 hy)
    (le_of_not_ge (fun h => hl (hb.2 _ hy x hx' _ (ha.1 (min'_mem _ _)) h (min'_le _ _ hx))))
    (le_of_not_ge (fun h => hu (hb.2 x hx' _ hy _ (ha.1 (max'_mem _ _)) (le_max' _ _ hx) h)))

variable {β σ : Type} [Fintype σ]

theorem free_pair (U : Finset ℚ) (hu : Interval T U) (E : Finset β)
    (col : β → σ) (full chosen : β → Finset ℚ)
    (hb : ∀ i ∈ E, Interval T (full i) ∧ U.card ≤ (full i).card)
    (hd : ∀ i ∈ E, ∀ j ∈ E, col i = col j →
      ∀ t ∈ full i, t ∈ full j → i = j)
    (hs : ∀ i ∈ E, Interval T (chosen i) ∧ chosen i ⊆ full i)
    (K : Finset ℕ) (cand : ℕ → Finset ℚ)
    (hk : ∀ k ∈ K, Interval T (cand k) ∧ cand k ⊆ U)
    (hp : ∀ k ∈ K, ∀ l ∈ K, ∀ t ∈ cand k, t ∈ cand l → k = l)
    (hn : 4*Fintype.card σ < K.card) :
    ∃ k ∈ K, ∀ i ∈ E, ∀ t ∈ cand k, ∀ u ∈ cand k, t ∈ chosen i ↔ u ∈ chosen i := by
  let near := E.filter fun i => (U ∩ full i).Nonempty
  have hnear : near.card ≤ 2 * Fintype.card σ := by
    let atSlot := fun t => E.filter fun i => t ∈ full i
    have hc (t : ℚ) : (atSlot t).card ≤ Fintype.card σ := by
      rw [← card_univ]
      apply card_le_card_of_injOn col (fun _ _ => mem_univ _)
      intro i hi j hj he
      obtain ⟨hi,hit⟩ := mem_filter.mp hi
      obtain ⟨hj,hjt⟩ := mem_filter.mp hj
      exact hd _ hi _ hj he t hit hjt
    have hsub : near ⊆ (ends U).biUnion atSlot := by
      intro i hi
      obtain ⟨hi,ht⟩ := mem_filter.mp hi
      have hnd : ¬ Disjoint (ends U) (full i) := fun h =>
        (card_lt_card (contained hu (hb i hi).1 ht h)).not_ge (hb i hi).2
      obtain ⟨t,ht,hit⟩ := not_disjoint_iff.mp hnd
      exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hi,hit⟩⟩
    exact (card_le_card hsub).trans ((card_biUnion_le).trans
      ((sum_le_card_nsmul _ _ _ (fun t _ => hc t)).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (ends_size _))))
  let blocked (t : ℚ) := K.filter fun k => t ∈ cand k
  have hblocked (t : ℚ) : (blocked t).card ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    exact hp k (mem_filter.mp hk).1 l (mem_filter.mp hl).1 t
      (mem_filter.mp hk).2 (mem_filter.mp hl).2
  let bad (i : β) := (ends (chosen i)).biUnion blocked
  have hbad (i : β) : (bad i).card ≤ 2 := by
    exact (card_biUnion_le).trans ((sum_le_card_nsmul _ _ _ (fun t _ => hblocked t)).trans
      (by rw [smul_eq_mul,mul_one]; exact ends_size _))
  have hcount : (near.biUnion bad).card < K.card := by
    apply (card_biUnion_le).trans_lt
    apply (sum_le_card_nsmul _ _ _ (fun i _ => hbad i)).trans_lt
    rw [smul_eq_mul]
    omega
  obtain ⟨k,hk',hno⟩ := exists_mem_notMem_of_card_lt_card hcount
  refine ⟨k,hk',?_⟩
  intro i hi t ht u hv
  have hall (x : ℚ) (hx : x ∈ cand k) (hm : x ∈ chosen i) : cand k ⊆ chosen i := by
    have hi' : i ∈ near := mem_filter.mpr ⟨hi,x,
      mem_inter.mpr ⟨(hk _ hk').2 hx,(hs _ hi).2 hm⟩⟩
    have he : Disjoint (ends (chosen i)) (cand k) := disjoint_left.mpr fun y hy hy' =>
      hno (mem_biUnion.mpr ⟨i,hi',mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hk',hy'⟩⟩⟩)
    exact (contained (hs _ hi).1 (hk _ hk').1 ⟨x,mem_inter.mpr ⟨hm,hx⟩⟩ he).1
  exact ⟨fun h => hall t ht h hv,fun h => hall u hv h ht⟩

end
end DSA.Batch.Change
