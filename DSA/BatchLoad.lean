/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchCuts

@[expose] public section

/-!
# Comparing batch loads with the original load

Two hulls can contain absent members and at most one batch is short.
Charge their whole weight. The other active batches use disjoint sets
of live requests. An optional extra term pays for redirections.
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι β : Type} [LinearOrder β] [Fintype β]

def total (X : Instance ι) (s : Finset ι) := ∑ i ∈ s, (X.height i:ℝ)

structure Line (X : Instance ι) (Y : Instance β) (m : β → Finset ι) (S : Finset ι)
    (v : ℝ) : Prop extends Hulls X Y m where
  positive : 0 < v
  sub : ∀ b, m b ⊆ S
  dis : ∀ b c, b ≠ c → Disjoint (m b) (m c)
  bound : ∀ b, total X (m b) ≤ v
  short : (univ.filter fun b => total X (m b) < v).card ≤ 1

variable [Fintype ι] {X : Instance ι} {Y : Instance β} {m : β → Finset ι}
    {S : Finset ι} {v : ℝ}

def active (X : Instance ι) (s : Finset ι) (t : ℚ) := s.filter fun i => X.Active i t

namespace Line

omit [Fintype ι] in
theorem compare (h : Line X Y m S v) (t : ℚ) (w : ι → ℝ) (u c : β → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ b, 0 ≤ c b) (hu : ∀ b, u b ≤ v)
    (good : ∀ b, total X (m b) = v → (∀ i ∈ m b, X.Active i t) →
      u b ≤ (∑ i ∈ m b, w i) + c b) :
    ∑ b ∈ Y.live t, u b ≤ (∑ i ∈ active X S t, w i) + ∑ b ∈ Y.live t, c b + 3*v := by
  let L := Y.live t
  let D := missing X Y m t ∪ (univ.filter fun b => total X (m b) < v)
  let G := L \ D
  have hd : D.card ≤ 3 := (card_union_le _ _).trans (Nat.add_le_add (h.missing_le t) h.short)
  have he (b : β) (hb : b ∈ G) : total X (m b) = v ∧ ∀ i ∈ m b, X.Active i t := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hb
    refine ⟨le_antisymm (h.bound b) (not_lt.mp fun hh => hn
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩))),?_⟩
    intro i hi
    by_contra hni
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hl,i,hi,hni⟩))
  have hg : G.biUnion m ⊆ active X S t := by
    intro i hi
    obtain ⟨b,hb,hj⟩ := mem_biUnion.mp hi
    exact mem_filter.mpr ⟨h.sub _ hj,(he b hb).2 i hj⟩
  have hdis : Set.PairwiseDisjoint (G : Set β) m := fun b _ c _ hn => h.dis b c hn
  have hd' : ∑ b ∈ L ∩ D, u b ≤ 3*v := by
    apply (sum_le_card_nsmul _ _ v (fun i _ => hu i)).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast ((card_le_card inter_subset_right).trans hd : (L ∩ D).card ≤ 3))
      h.positive.le
  have hh : L \ (L ∩ D) = G := by ext; simp [G]
  rw [← sum_sdiff (show L ∩ D ⊆ Y.live t from inter_subset_left) (f := u),hh]
  apply add_le_add _ hd'
  apply (sum_le_sum (s := G) fun b hb => good _ (he b hb).1 (he b hb).2).trans
  rw [sum_add_distrib,← sum_biUnion hdis]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg hg (fun i hi _ => hw i (mem_filter.mp hi).1))
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => hc i))

omit [Fintype ι] in
theorem count (h : Line X Y m S v) (t : ℚ) :
    ((Y.live t).card:ℝ)*v ≤ total X (active X S t) + 3*v := by
  have hs := h.compare t (fun i => (X.height i:ℝ)) (fun _ => v) (fun _ => 0)
    (fun i _ => (X.height_pos i).le) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ he _ => by rw [add_zero]; exact he.ge)
  simpa [nsmul_eq_mul,total] using hs

end Line
end DSA.Batch
