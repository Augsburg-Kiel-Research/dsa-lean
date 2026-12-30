/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangePairRows
public import DSA.ChangePivot

@[expose] public section

namespace DSA.Batch.Change.Intersections
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {A S : Finset ι} {x z : ℚ}
    {i j : ι} {xs : List Record} {q : ℕ}

theorem value_le : value (input X A S) (x,z) ≤ q ↔
    ∀ J ⊆ edges X A S x z, Stabbing.Apart (first X) (last X) J → J.card ≤ q := by
  have hv : ∀ i ∈ rowsAt (input X A S) (x,z), i.1 < i.2.1 ∧ i.2.2 = 1 := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_rows.mp hi
    exact ⟨valid he,rfl⟩
  rw [value,Stabbing.select_iff _ hv]
  constructor
  · rintro ⟨T,ht,hh⟩ J hj ha
    have hu : Stabbing.Hits (first X) (last X) (edges X A S x z) T :=
      fun e he => hh (job X e) (mem_rows.mpr ⟨e,he,rfl⟩)
    exact (Stabbing.dual hu hj ha).trans ht
  · intro h
    obtain ⟨J,hj,ha,T,ht,he⟩ := Stabbing.greedy
      (show ∀ e ∈ edges X A S x z, first X e < last X e from fun _ hu => valid hu)
    refine ⟨T,he.trans_le (h _ hj ha),?_⟩
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_rows.mp hi
    exact ht _ he

theorem swap (X : Instance ι) (A S : Finset ι) (x z : ℚ) :
    edges X A S x z = edges X A S z x := by
  have hh : view X A x z = view X A z x := by
    ext
    simp [view,Visible,or_comm]
  unfold edges
  rw [hh]

theorem replace_start (X : Instance ι) (A : Finset ι) (ha : A.Nonempty) (x : ℚ) :
    ∃ i ∈ A, ∀ j ∈ A, X.Active j x → X.Active j (X.start i) := by
  by_cases hn : (A.filter fun i => X.Active i x).Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image _ X.start hn
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    exact ⟨i,hi,fun j hj h => ⟨hm _ (mem_filter.mpr ⟨hj,h⟩),hx.1.trans_lt h.2⟩⟩
  obtain ⟨i,hi⟩ := ha
  exact ⟨i,hi,fun j hj h => False.elim (hn ⟨j,mem_filter.mpr ⟨hj,h⟩⟩)⟩

theorem exact_count : compute (input X A S) ≤ q ↔ DisjointBound X A S q := by
  rw [compute_le]
  constructor
  · intro h x z _ J hj ha
    by_cases hn : A.Nonempty
    · obtain ⟨i,hi,hi'⟩ := replace_start X A hn x
      obtain ⟨j,hj',hj''⟩ := replace_start X A hn z
      have hh (k : ι) (hk : k ∈ A) : X.start k ∈ (input X A S).map Prod.fst :=
        List.mem_map.mpr ⟨recOf X S k,List.mem_map.mpr ⟨_,mem_toList.mpr hk,rfl⟩,rfl⟩
      have hs : view X A x z ⊆ view X A (X.start i) (X.start j) := by
        intro a he
        obtain ⟨he,hv⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨he,Or.imp (hi' _ he) (hj'' _ he) hv⟩
      refine value_le.mp (h (X.start i,X.start j) (List.mem_product.mpr ⟨hh i hi,hh j hj'⟩))
        J ?_ ha
      intro e he
      obtain ⟨hm,hk⟩ := mem_filter.mp (hj he)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hs (mem_product.mp hm).1,hs (mem_product.mp hm).2⟩,hk⟩
    · have he : J = ∅ := eq_empty_iff_forall_notMem.mpr (fun e he =>
        hn ⟨_,(mem_filter.mp (mem_product.mp (mem_filter.mp (hj he)).1).1).1⟩)
      simp [he]
  · rintro h ⟨x,z⟩ _
    rw [value_le]
    rcases le_total x z with hx|hz
    · exact h x z hx
    · rw [swap X A S x z]
      exact h z x hz

end
end DSA.Batch.Change.Intersections
