/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinStack

@[expose] public section

/-!
# Grouping central requests

Sort by group, then by end, then by start. The active portion of
each group after the common slot is consecutive. Before the common
slot the same holds whenever each group respects both endpoint
orders. The union of the row masks costs at most two extra row
widths per group.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

/-- A tie-breaker, specialized to numerical labels in tape implementations. -/
class Naming (ι : Type) where
  label : ι ↪ ℕ

noncomputable instance (priority := low) {ι : Type} [Fintype ι] : Naming ι where
  label := (Fintype.equivFin ι).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

instance {n : ℕ} : Naming (Fin n) where
  label := ⟨Fin.val,Fin.val_injective⟩

variable {ι γ : Type} [Fintype ι] [Naming ι] [LinearOrder γ]
variable {X : Instance ι} {t x B : ℚ} {tag : ι → γ}

abbrev SortKey (γ : Type) := γ ×ₗ (ℚ ×ₗ (ℚ ×ₗ ℕ))

noncomputable def rank (X : Instance ι) (tag : ι → γ) (i : ι) : SortKey γ :=
  toLex (tag i,toLex (X.stop i,toLex (X.start i,Naming.label i)))

noncomputable def position (X : Instance ι) (t : ℚ) (tag : ι → γ) :=
  addr X (X.live t) (rank X tag)

omit [Fintype ι] [LinearOrder γ] in
theorem rank_inj (X : Instance ι) (tag : ι → γ) : Function.Injective (rank X tag) := by
  intro i j h
  simp [rank] at h
  exact h.2.2.2

omit [Fintype ι] in
theorem rank_tag {i j : ι} (h : rank X tag i ≤ rank X tag j) : tag i ≤ tag j := by
  rw [rank,rank,Prod.Lex.toLex_le_toLex] at h
  exact h.elim le_of_lt (fun he => he.1.le)

omit [Fintype ι] in
theorem tag_rank (X : Instance ι) {i j : ι} (h : tag i < tag j) :
    rank X tag i < rank X tag j := Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

omit [Fintype ι] in
theorem rank_end {i j : ι} (h : rank X tag i ≤ rank X tag j) (he : tag i = tag j) :
    X.stop i ≤ X.stop j ∧ (X.stop i = X.stop j → X.start i ≤ X.start j) := by
  simp only [rank,Prod.Lex.toLex_le_toLex,he,lt_self_iff_false,false_or,true_and] at h
  rcases h with hh|⟨hh,h⟩
  · exact ⟨hh.le,fun h => False.elim (hh.ne h)⟩
  · exact ⟨hh.le,fun _ => h.elim le_of_lt (fun he => he.1.le)⟩

def Ordered (X : Instance ι) (t : ℚ) (tag : ι → γ) :=
  ∀ i ∈ X.live t, ∀ j ∈ X.live t, tag i = tag j → X.start i < X.start j → X.stop i ≤ X.stop j

theorem active_group (ho : t ≤ x ∨ Ordered X t tag) (g : γ) :
    Consecutive (X.live t) ((present X (X.live t) x).filter fun i => tag i = g) (rank X tag) := by
  intro i hi j hj u hu ha hb
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  obtain ⟨hj,hg'⟩ := mem_filter.mp hj
  obtain ⟨_,hs⟩ := mem_filter.mp hi
  obtain ⟨hj,ht⟩ := mem_filter.mp hj
  have he : tag u = g := le_antisymm ((rank_tag hb).trans_eq hg')
    (hg.symm.trans_le (rank_tag ha))
  have hl := (rank_end ha (hg.trans he.symm)).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hu,?_,hs.2.trans_le hl⟩,he⟩
  rcases ho with h|h
  · exact (X.mem_live.mp hu).1.trans h
  · by_contra! hn
    obtain ⟨hl,hh⟩ := rank_end hb (he.trans hg'.symm)
    have hv := h j hj u hu (hg'.trans he.symm) (ht.1.trans_lt hn)
    exact hn.not_ge ((hh (le_antisymm hl hv)).trans ht.1)

theorem groups_cover (hb : 0 < B) (ho : t ≤ x ∨ Ordered X t tag)
    (A : Finset γ) (ha : ∀ i ∈ X.live t, tag i ∈ A) :
    Cover X (position X t tag) (present X (X.live t) x) B (A.card * (2*B)) := by
  let S := present X (X.live t) x
  let part (g : γ) := S.filter fun i => tag i = g
  have hp (g : γ) : Cover X (position X t tag) (part g) B (2*B) :=
    consecutive_cover (rank_inj X tag)
      ((filter_subset _ _).trans (filter_subset _ _)) (active_group ho g) hb X
  unfold Cover at hp
  choose F hw hv using hp
  have hm : ∀ i ∈ S, tag i ∈ A := fun _ hi => ha _ (mem_filter.mp hi).1
  refine ⟨A.biUnion F,?_,?_⟩
  · have hs : ∑ g ∈ A, mass X (part g) = mass X S := sum_fiberwise_of_maps_to hm X.height
    calc
      _ ≤ ((∑ g ∈ A, (F g).card : ℕ):ℚ)*B :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) hb.le
      _ = ∑ g ∈ A, ((F g).card:ℚ)*B := by rw [Nat.cast_sum,sum_mul]
      _ ≤ ∑ g ∈ A, (mass X (part g)+2*B) := sum_le_sum (fun g _ => hw g)
      _ = _ := by rw [sum_add_distrib,hs,sum_const,nsmul_eq_mul]
  · intro k hk j hj
    exact hv (tag j) k (fun h => hk (mem_biUnion.mpr ⟨_,hm _ hj,h⟩)) j (mem_filter.mpr ⟨hj,rfl⟩)

end DSA.Join.Pivot
