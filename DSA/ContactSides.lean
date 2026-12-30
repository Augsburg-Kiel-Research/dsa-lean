/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactLoad

@[expose] public section

/-!
# Boundary cells of medium requests
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] (p : Params) (X : Instance ι) (y : ι → ℝ)

def sides (j : ι) : Finset ℕ :=
  {col p y j,cell p (anchor p (y j)+X.height j)}

def used (m : Finset ι) (t : ℚ) := (boundary p X m t).biUnion (sides p X y)

def keep (m : Finset ι) := (small p X \ m).filter fun i =>
  ∀ j ∈ medium p X \ m, X.Meet i j → col p y i ∉ sides p X y j

theorem kept (m : Finset ι) : keep p X y m ⊆ small p X :=
  (filter_subset _ _).trans sdiff_subset

theorem used_size (m : Finset ι) (t : ℚ) :
    (used p X y m t).card ≤ (boundary p X m t).card*2 := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := boundary p X m t) (f := fun i => (sides p X y i).card)
    (g := fun _ => 2) (fun i _ => (card_insert_le _ _).trans (by simp))

variable {X y} {H : ℝ} {m : Finset ι}

theorem obstruction (hy : X.Fits y H) {i j : ι} (hi : i ∈ keep p X y m)
    (hj : j ∈ medium p X \ m) (hm : X.Meet i j) :
    Separate (anchor p (y j)) (X.height j) (cut p (col p y i)) p.W := by
  have hn : i ≠ j := by
    rintro rfl
    exact (not_lt.mpr (mem_filter.mp (kept p _ _ _ hi)).2)
      (mem_filter.mp (mem_sdiff.mp hj).1).2.1
  have he := (mem_filter.mp hi).2 j hj hm
  have hd := left p (anchor_pos p (hy.bottom i))
  have hu := right p (anchor p (y i))
  change cut p (col p y i) ≤ _ at hd
  change _ < cut p (col p y i)+(p.W:ℝ) at hu
  have hh (k : ι) : (X.height k:ℝ) ≤ (1+(p.a:ℝ))*X.height k :=
    le_mul_of_one_le_left (X.height_pos k).le (by linarith [error p])
  unfold Separate
  by_contra! h
  rcases order p hy hn hm with ho|ho
  · have hs : cut p (col p y i) ≤ anchor p (y j) := by
      linarith [hh i,X.height_pos i]
    exact he (mem_insert.mpr (.inl (index p hs h.2).symm))
  · have hs : anchor p (y j)+X.height j < cut p (col p y i)+(p.W:ℝ) := by
      linarith [hh j]
    exact he (mem_insert.mpr (.inr (mem_singleton.mpr (index p h.1.le hs).symm)))

theorem lost_in (y : ι → ℝ) (m : Finset ι) (t : ℚ) :
    active X (small p X \ keep p X y m) t ⊆ active X (small p X ∩ m) t ∪
      (used p X y m t).biUnion (fun b => (active X (small p X) t).filter fun i => col p y i = b) := by
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  obtain ⟨hs,hk⟩ := mem_sdiff.mp hi
  by_cases hm : i ∈ m
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hs,hm⟩,ht⟩)
  have he := mem_sdiff.mpr ⟨hs,hm⟩
  have hbad : ¬∀ j ∈ medium p X \ m, X.Meet i j → col p y i ∉ sides p X y j :=
    fun h => hk (mem_filter.mpr ⟨he,h⟩)
  push Not at hbad
  obtain ⟨j,hj,hij,hc⟩ := hbad
  have hb : j ∈ boundary p X m t := mem_filter.mpr ⟨hj,i,mem_filter.mpr ⟨he,ht⟩,hij⟩
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_biUnion.mpr ⟨j,hb,hc⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hs,ht⟩,rfl⟩⟩)

end
end DSA.Batch.Contact
