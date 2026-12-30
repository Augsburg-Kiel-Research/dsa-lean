/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Marking a time interval

This is Raman’s marking rule as presented by Jansen and Mömke in
“A tree of time intervals”, [Hexagon 2612.11505v1](https://hexagonmath.org/2612.11505v1).
See NOTES.md for the history of this running-time refinement.

Here X has the envelope widths as its heights. At each node A is the set
of requests passed to that node. We may use arbitrary finite sets of
rational slots. A slot is named by its left endpoint.
-/
namespace DSA.Time

open Finset
variable {ι : Type} (X : Instance ι)

/-- Labels active at both slots. -/
def shared (A : Finset ι) (s t : ℚ) := A.filter fun i => X.Active i s ∧ X.Active i t

def width (A : Finset ι) : ℚ := ∑ i ∈ A, X.height i

theorem width_nonneg (A : Finset ι) : 0 ≤ width X A :=
  sum_nonneg fun i _ => (X.pos i).le

theorem width_mono {A B : Finset ι} (h : A ⊆ B) : width X A ≤ width X B :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => (X.pos i).le

theorem width_union [DecidableEq ι] (A B : Finset ι) :
    width X (A ∪ B) ≤ width X A + width X B := by
  have h := sum_union_inter (s₁ := A) (s₂ := B) (f := X.height)
  exact (le_add_of_nonneg_right (width_nonneg X (A ∩ B))).trans h.le

theorem active_between {i : ι} {s t u : ℚ} (hs : X.Active i s) (hu : X.Active i u)
    (hst : s ≤ t) (htu : t ≤ u) : X.Active i t :=
  ⟨hs.1.trans hst, htu.trans_lt hu.2⟩

theorem shared_mono {A : Finset ι} {s t u : ℚ} (hst : s ≤ t) (htu : t ≤ u) :
    shared X A s u ⊆ shared X A t u := by
  intro i hi
  obtain ⟨ha, hs, hu⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ha, active_between X hs hu hst htu, hu⟩

/-- Unit starting at mark s, up to but excluding the next mark. -/
def InUnit (M : Finset ℚ) (s t : ℚ) : Prop :=
  s ∈ M ∧ s ≤ t ∧ ∀ u ∈ M, s < u → t < u

theorem InUnit.unique {M : Finset ℚ} {s r t : ℚ}
    (h : InUnit M s t) (g : InUnit M r t) : s = r :=
  le_antisymm (le_of_not_gt fun hlt => (g.2.2 s h.1 hlt).not_ge h.2.1)
    (le_of_not_gt fun hlt => (h.2.2 r g.1 hlt).not_ge g.2.1)

/-- The separation property holds even for nonconsecutive marks. -/
structure Marked (A : Finset ι) (α : ℚ) (S M : Finset ℚ) : Prop where
  subset : M ⊆ S
  sparse : ∀ s ∈ M, ∀ t ∈ M, s < t → width X (shared X A s t) < α
  cover : ∀ t ∈ S, ∃ s, InUnit M s t ∧ (s = t ∨ α ≤ width X (shared X A s t))

/-- Inductively append the last slot. It becomes a new mark exactly when
the overlap with the previous mark is strictly below the threshold. -/
theorem mark (A : Finset ι) (α : ℚ) (S : Finset ℚ) : ∃ M, Marked X A α S M := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let t := S.max' h
      have ht : t ∈ S := S.max'_mem h
      obtain ⟨M, hm⟩ := ih (S.erase t) (erase_ssubset ht)
      have old (u : ℚ) (hu : u ∈ S.erase t) : u < t :=
        lt_of_le_of_ne (le_max' S u (mem_of_mem_erase hu)) (mem_erase.mp hu).1
      have hs : M ⊆ S := hm.subset.trans (erase_subset _ _)
      by_cases existsMark : ∃ m ∈ M, α ≤ width X (shared X A m t)
      · obtain ⟨m, hmM, hc⟩ := existsMark
        let z := M.max' ⟨m, hmM⟩
        have hz : z ∈ M := max'_mem M _
        have hzt := old z (hm.subset hz)
        refine ⟨M,hs,hm.sparse,?_⟩
        intro u hu
        by_cases e : u = t
        · subst u
          exact ⟨z, ⟨hz, hzt.le, fun r hr hzr => ((le_max' M r hr).not_gt hzr).elim⟩,
            Or.inr (hc.trans (width_mono X (shared_mono X (le_max' M m hmM) hzt.le)))⟩
        · exact hm.cover u (mem_erase.mpr ⟨e, hu⟩)
      · refine ⟨insert t M, insert_subset ht hs, ?_, ?_⟩
        · intro u hu v hv huv
          rcases mem_insert.mp hu with rfl | hu
          · exact ((le_max' S v (insert_subset ht hs hv)).not_gt huv).elim
          rcases mem_insert.mp hv with rfl | hv
          · exact lt_of_not_ge fun hh => existsMark ⟨u,hu,hh⟩
          · exact hm.sparse u hu v hv huv
        · intro u hu
          by_cases e : u = t
          · subst u
            exact ⟨t, ⟨mem_insert_self _ _, le_rfl, fun _ _ ht => ht⟩, Or.inl rfl⟩
          have hmem := mem_erase.mpr ⟨e, hu⟩
          obtain ⟨s, ⟨hs, he, next⟩, hp⟩ := hm.cover u hmem
          refine ⟨s, ⟨mem_insert_of_mem hs, he, ?_⟩, hp⟩
          intro r hr hr'
          rcases mem_insert.mp hr with rfl | hr
          · exact old u hmem
          · exact next r hr hr'
    · exact ⟨∅, empty_subset _, by simp, by simp [not_nonempty_iff_eq_empty.mp h]⟩

variable {X} {A : Finset ι} {α : ℚ} {S M : Finset ℚ}

theorem Marked.two (h : Marked X A α S M) {B : Finset ι} (hB : B ⊆ A)
    {s t : ℚ} (hs : s ∈ M) (ht : t ∈ M) (hne : s ≠ t)
    (both : ∀ i ∈ B, X.Active i s ∧ X.Active i t) : width X B < α := by
  rcases lt_or_gt_of_ne hne with le | le
  · exact (width_mono X (fun i hi => mem_filter.mpr ⟨hB hi, both i hi⟩)).trans_lt
      (h.sparse s hs t ht le)
  · exact (width_mono X (fun i hi => mem_filter.mpr ⟨hB hi, (both i hi).symm⟩)).trans_lt
      (h.sparse t ht s hs le)

def hits (X : Instance ι) (M : Finset ℚ) (i : ι) := M.filter (X.Active i)

def Long (X : Instance ι) (M : Finset ℚ) (i : ι) := 3 ≤ (hits X M i).card

/-- Two marks on either side of the beginning of a unit suffice. Choosing
the latest start or earliest end in the group avoids predecessor indexing. -/
theorem Marked.long_width (h : Marked X A α S M) (ha : 0 < α) (s : ℚ)
    (B : Finset ι) (hB : B ⊆ A) (hl : ∀ i ∈ B, Long X M i)
    (touch : ∀ i ∈ B, ∃ t, InUnit M s t ∧ X.Active i t) :
    width X B ≤ 2 * α := by
  classical
  let L := B.filter fun i => 1 < ((hits X M i).filter fun r => r ≤ s).card
  let R := B.filter fun i => 1 < ((hits X M i).filter fun r => ¬r ≤ s).card
  have sub : B ⊆ L ∪ R := by
    intro i hi
    have hc := Finset.card_filter_add_card_filter_not (s := hits X M i) (fun r => r ≤ s)
    have hg : 3 ≤ (hits X M i).card := hl i hi
    simp only [L, R, mem_union, mem_filter, hi, true_and]
    omega
  have ll : width X L < α := by
    by_cases ne : L.Nonempty
    · obtain ⟨i,hi,last⟩ := exists_max_image L X.start ne
      obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (mem_filter.mp hi).2
      have all (r : ℚ) (hr : r ∈ (hits X M i).filter fun r => r ≤ s) :
          r ∈ M ∧ ∀ j ∈ L, X.Active j r := by
        obtain ⟨hh,hrs⟩ := mem_filter.mp hr
        obtain ⟨hm,hact⟩ := mem_filter.mp hh
        refine ⟨hm,?_⟩
        intro j hj
        obtain ⟨t,hu,ht⟩ := touch j (mem_filter.mp hj).1
        exact ⟨(last j hj).trans hact.1, (hrs.trans hu.2.1).trans_lt ht.2⟩
      exact h.two ((filter_subset _ _).trans hB) (all u hu).1 (all v hv).1 huv
        fun j hj => ⟨(all u hu).2 j hj, (all v hv).2 j hj⟩
    · simpa [not_nonempty_iff_eq_empty.mp ne, width] using ha
  have rr : width X R < α := by
    by_cases ne : R.Nonempty
    · obtain ⟨i,hi,first⟩ := exists_min_image R X.stop ne
      obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (mem_filter.mp hi).2
      have all (r : ℚ) (hr : r ∈ (hits X M i).filter fun r => ¬r ≤ s) :
          r ∈ M ∧ ∀ j ∈ R, X.Active j r := by
        obtain ⟨hh,hrs⟩ := mem_filter.mp hr
        obtain ⟨hm,hact⟩ := mem_filter.mp hh
        refine ⟨hm,?_⟩
        intro j hj
        obtain ⟨t,hu,ht⟩ := touch j (mem_filter.mp hj).1
        exact ⟨ht.1.trans (hu.2.2 r hm (lt_of_not_ge hrs)).le, hact.2.trans_le (first j hj)⟩
      exact h.two ((filter_subset _ _).trans hB) (all u hu).1 (all v hv).1 huv
        fun j hj => ⟨(all u hu).2 j hj, (all v hv).2 j hj⟩
    · simpa [not_nonempty_iff_eq_empty.mp ne, width] using ha
  exact (width_mono X sub).trans ((width_union X L R).trans (by linarith))

end DSA.Time
