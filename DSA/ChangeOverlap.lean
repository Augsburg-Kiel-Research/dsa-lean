/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeAmounts

@[expose] public section

/-!
# When the two families can use the same address twice

If all served A indices are strictly later than all served B indices,
the largest B start is a common slot. This rules out excess combined
density even for the same rectangle.
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Comp
variable {d : Data p m n c} {H Z : ℝ} {ρ : Type} [Fintype ρ] (C : Comp d H Z ρ)

def rect (r : ρ) (x : ℝ) := Area.covers (C.start r) (C.width r) x

theorem disjoint {a b h k x : ℝ} (ha : Area.covers a h x)
    (hb : Area.covers b k x) (h : Separate a h b k) : False := by
  rcases h with h|h
  · exact ha.2.not_ge (h.trans hb.1)
  · exact hb.2.not_ge (h.trans ha.1)

theorem at_one {r : ρ} (u : Bool) (t : ℚ)
    (ht : ∀ i, C.serves u r i → ∀ k, d.instanceOf.Active (i,u,some k) t) :
    C.amount u (some r) =
      ∑ i ∈ active d.instanceOf (family m n u) t, C.share i (some r) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro j hj hn
  obtain ⟨i,k,rfl⟩ := mem_family.mp hj
  apply le_antisymm _ (C.portions.nonneg _ (d.copy_small _ _ _) _)
  exact le_of_not_gt fun h => hn (mem_filter.mpr ⟨hj,ht i ⟨_,h⟩ k⟩)

theorem together {r : ρ} (t : ℚ)
    (ht : ∀ u i, C.serves u r i → ∀ k, d.instanceOf.Active (i,u,some k) t) :
    C.amount true (some r) + C.amount false (some r) ≤ C.width r := by
  have hd : Disjoint (active d.instanceOf (family m n true) t)
      (active d.instanceOf (family m n false) t) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨i,k,rfl⟩ := mem_family.mp (mem_filter.mp hi).1
    obtain ⟨j,l,h⟩ := mem_family.mp (mem_filter.mp hj).1
    simp at h
  have hs (u : Bool) : active d.instanceOf (family m n u) t ⊆
      active d.instanceOf (small p d.instanceOf) t :=
    filter_subset_filter _ (fun _ hi => (mem_filter.mp (d.family_active _ hi)).1)
  rw [C.at_one _ t (ht true),C.at_one _ t (ht false),← sum_union hd]
  exact (sum_le_sum_of_subset_of_nonneg (union_subset (hs true) (hs false))
    (fun _ hi _ => C.portions.nonneg _ (mem_filter.mp hi).1 _)).trans (C.rooms _ _)

theorem overlap {r s : ρ} {x : ℝ} (hr : C.rect r x) (hs : C.rect s x)
    (ha : 0 < C.amount true (some r)) (hb : 0 < C.amount false (some s))
    (he : r = s → C.width r < C.amount true (some r) + C.amount false (some s)) :
    ∃ i j, C.serves true r i ∧ C.serves false s j ∧ i ≤ j := by
  by_contra hn
  have after (i j : Fin m) (hi : C.serves true r i) (hj : C.serves false s j) : j < i :=
    lt_of_not_ge fun h => hn ⟨i,j,hi,hj,h⟩
  let V := univ.filter (C.serves false s)
  have hv : V.Nonempty := by
    obtain ⟨j,hj⟩ := C.positive hb
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let l := V.max' hv
  have hl : C.serves false s l := (mem_filter.mp (max'_mem _ hv)).2
  let t : ℚ := m+l.val+1
  have hl' : (l.val:ℚ) < m := by exact_mod_cast l.isLt
  have h₁ (i : Fin m) (hi : C.serves true r i) (k : Fin n) :
      d.instanceOf.Active (i,true,some k) t := by
    have hh : (l.val:ℚ) < i.val := by exact_mod_cast after _ _ hi hl
    have hu : (i.val:ℚ) < m := by exact_mod_cast i.isLt
    dsimp [Instance.Active,Data.instanceOf,t]
    constructor <;> linarith [Nat.cast_nonneg (α := ℚ) l.val]
  have h₂ (j : Fin m) (hj : C.serves false s j) (k : Fin n) :
      d.instanceOf.Active (j,false,some k) t := by
    have hh : (j.val:ℚ) ≤ l.val := by exact_mod_cast (show j ≤ l from
      le_max' V _ (mem_filter.mpr ⟨mem_univ _,hj⟩))
    dsimp [Instance.Active,Data.instanceOf,t]
    constructor <;> linarith [Nat.cast_nonneg (α := ℚ) j.val]
  by_cases hn : r = s
  · subst s
    exact (he rfl).not_ge (C.together t (by rintro (_|_); exact h₂; exact h₁))
  · obtain ⟨i,hi⟩ := C.positive ha
    obtain ⟨k,hk⟩ := C.contains hi
    obtain ⟨u,hu⟩ := C.contains hl
    exact disjoint hr hs (C.apart _ _ hn t (hk.live (h₁ _ hi k)) (hu.live (h₂ _ hl u)))

def front (u : Bool) (i : Fin m) (x : ℝ) := Area.covers (C.address (i,u,none)) d.h x

theorem left {r : ρ} {x : ℝ} (hr : C.rect r x) {i j : Fin m} (hi : C.front true i x)
    (hj : C.serves true r j) : i ≤ j := by
  by_contra! h
  obtain ⟨k,hk⟩ := C.contains hj
  have ht := d.instanceOf.active_start (j,true,some k)
  have hh : d.instanceOf.Active (i,true,none) (d.instanceOf.start (j,true,some k)) := by
    dsimp [Instance.Active,Data.instanceOf]
    have hl : (j.val:ℚ) < i.val := by exact_mod_cast h
    constructor <;> linarith [Nat.cast_nonneg (α := ℚ) j.val]
  exact disjoint hi hr (C.free _ (d.front_big i true) _ _ hh (hk.live ht))

theorem right {r : ρ} {x : ℝ} (hr : C.rect r x) {i j : Fin m} (hi : C.front false i x)
    (hj : C.serves false r j) : j ≤ i := by
  by_contra! h
  obtain ⟨k,hk⟩ := C.contains hj
  let t : ℚ := 2*m+j.val
  have hl : (i.val:ℚ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  have hp := Nat.cast_nonneg (α := ℚ) i.val
  have hh : (j.val:ℚ) < m := by exact_mod_cast j.isLt
  have ht : d.instanceOf.Active (j,false,some k) t := by
    dsimp [Instance.Active,Data.instanceOf,t]
    constructor <;> linarith
  have hu : d.instanceOf.Active (i,false,none) t := by
    dsimp [Instance.Active,Data.instanceOf,t]
    constructor <;> linarith
  exact disjoint hi hr (C.free _ (d.front_big i false) _ _ hu (hk.live ht))

end Comp
end
end DSA.Batch.Change.Fronts
