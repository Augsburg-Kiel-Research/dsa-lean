/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityProject
public import DSA.Hardness.GridBand

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

variable {ι : Type} [Fintype ι] {H : ℕ} (B : Grid.Band ι H)

def totalScore (R S : Finset ℕ) :=
  ∑ i, score ((B.c i).between R) ((B.c i).between S)

theorem score_between (c : Grid.Chamber) (R S : Finset ℕ) :
    score (c.between R) (c.between S) =
      score (Ico c.lo c.hi ∩ R) (Ico c.lo c.hi ∩ S) := by
  let f := fun t => t - c.lo
  let g := fun s : Finset ℕ => s.image f
  let T := (Ico c.lo c.hi ∩ R).image (bucket (Ico c.lo c.hi ∩ S))
  have undo (s : Finset ℕ) (hs : s ∈ T) : (g s).image (c.lo+·) = s := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    unfold g
    rw [image_image]
    refine (image_congr (g := id) ?_).trans image_id
    intro z hz
    exact Nat.add_sub_of_le (mem_Ico.mp (mem_inter.mp (mem_bucket.mp hz).1).1).1
  have inj : Set.InjOn g ↑T := by
    intro u hu v hv e
    rw [← undo _ hu, ← undo _ hv,e]
  have eq : (c.between R).image (bucket (c.between S)) = T.image g := by
    unfold T Grid.Chamber.between
    rw [image_image,image_image]
    apply image_congr
    intro x hx
    have := (mem_Ico.mp (mem_inter.mp hx).1).1
    ext z
    simp only [Function.comp_apply,mem_bucket,mem_image,g,f]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,lt⟩
      exact ⟨t,⟨ht,by omega⟩,rfl⟩
    · rintro ⟨t,⟨ht,lt⟩,rfl⟩
      have := (mem_Ico.mp (mem_inter.mp ht).1).1
      exact ⟨⟨t,ht,rfl⟩,by omega⟩
  unfold score
  rw [eq,card_image_of_injOn inj]

theorem totalScore_eq (R S : Finset ℕ) :
    totalScore B R S =
      ∑ i, score (Ico (B.c i).lo (B.c i).hi ∩ R) (Ico (B.c i).lo (B.c i).hi ∩ S) :=
  sum_congr rfl fun _ _ => score_between _ _ _

end DSA.Hardness.Arity
