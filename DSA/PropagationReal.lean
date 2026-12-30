/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationRank

@[expose] public section

namespace DSA.Project.RealDepth
open Finset
open scoped Classical
noncomputable section

/-- Left endpoints of the positive-depth pieces of depth at most j.
There is one such key per piece since the half-open depth changes
only at a cut and the last cut has depth zero. -/
def shallow (F : Finset Segment) (j : ℕ) :=
  (cuts F).filter fun x => 0 < (live F x).card ∧ (live F x).card ≤ j

/-- The counting lemma before rounding any real address. -/
theorem pieces {F S : Finset Segment} (p : Params)
    (hp : ∀ I ∈ F, I.1 < I.2) (hd : ∀ x, (live F x).card ≤ p.q)
    (hs : S ⊆ F) (hm : S.card*p.η ≤ (p.q:ℚ))
    (hr : ∀ I ∈ F, Reached F S p.r I) (j : ℕ) (hj : 0 < j) :
    (shallow F j).card ≤ p.J^j := by
  let f := fun x => (rank F x,rank F x+1)
  have he : Set.InjOn f (shallow F j) := by
    intro x hx y hy h
    exact inj F (mem_filter.mp hx).1 (mem_filter.mp hy).1 (congrArg Prod.fst h)
  have hsub : S.image (encode F) ⊆ family F := image_mono (encode F) hs
  have hreach : family F ⊆ ball (family F) (S.image (encode F)) p.r := by
    intro K hk
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hk
    exact (transport hs (hr _ hi)).2
  have hnum : (S.image (encode F)).card*p.η ≤ (p.q:ℚ) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) p.ηp.le).trans hm
  rw [← card_image_of_injOn he]
  refine (shallow_count (valid hp hd) hsub hreach p.hq _ _ ?_ ?_).trans (p.shallow_count hnum hj)
  · intro I hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    refine ⟨lt_add_of_pos_right _ zero_lt_one,ranked_cut hx,?_⟩
    change 0 < depth (family F) (rank F x) ∧ depth (family F) (rank F x) ≤ j
    rw [at_cut]
    exact hh
  · intro I hi J hj' h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj'
    change rank F x = rank F y at h
    simp [f,h]

end
end DSA.Project.RealDepth
