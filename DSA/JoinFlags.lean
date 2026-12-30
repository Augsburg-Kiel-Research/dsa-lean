/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinFaces

@[expose] public section

/-!
# Labeling nested signed faces

A labeling has no complementary pair along a chain. We pull the
parity identity back along the labeling. A chain longer than the
number of available unsigned labels must have a repeated label.
-/

namespace DSA.Join.Tucker
open Finset

abbrev Flags := Finset Face

structure Legal (n : ℕ) (S : Face) : Prop where
  valid : Valid S
  within : Within S n
  live : S.Nonempty

structure Chain (n : ℕ) (T : Flags) : Prop where
  legal : ∀ S ∈ T, Legal n S
  total : ∀ S ∈ T, ∀ U ∈ T, S ⊆ U ∨ U ⊆ S

structure Labeling (n m : ℕ) (f : Face → Vertex) : Prop where
  range : ∀ S, Legal n S → (f S).1 < m
  odd : ∀ S, Legal n S → f (rev S) = opp (f S)
  consistent : ∀ S T, Legal n S → Legal n T → S ⊆ T → opp (f S) ≠ f T

variable {n m : ℕ} {S : Face} {T : Flags} {f : Face → Vertex}

theorem Legal.reverse (h : Legal n S) : Legal n (rev S) :=
  ⟨h.valid.reverse,h.within.reverse,rev_nonempty h.live⟩

theorem Chain.insert (h : Chain n T) (hs : Legal n S) (ht : ∀ U ∈ T, S ⊆ U) :
    Chain n (insert S T) := by
  constructor
  · intro U hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hs
    · exact h.legal U hu
  · intro U hu V hv
    rcases mem_insert.mp hu with rfl|hu₁ <;> rcases mem_insert.mp hv with rfl|hv₁
    · exact Or.inl (Subset.refl _)
    · exact Or.inl (ht _ hv₁)
    · exact Or.inr (ht _ hu₁)
    · exact h.total _ hu₁ _ hv₁

namespace Labeling
variable (h : Labeling n m f)
include h

theorem usable (ht : Chain n T) : Valid (T.image f) ∧ Within (T.image f) m := by
  constructor
  · intro u hu ho
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨U,hu,he⟩ := mem_image.mp ho
    rcases ht.total _ hs _ hu with hs'|hu'
    · exact h.consistent _ _ (ht.legal _ hs) (ht.legal _ hu) hs' he.symm
    · exact h.consistent _ _ (ht.legal _ hu) (ht.legal _ hs) hu' (by rw [he,opp_opp])
  · intro u hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    exact h.range S (ht.legal _ hs)

theorem pull_large (ht : Chain n T) (hl : m < T.card) : pull phi f T = 0 := by
  have ha := h.usable ht
  exact ite_eq_right (ne_of_lt ((ha.1.bound ha.2).trans_lt hl))

theorem pull_relation (ht : Chain n T) (hne : T.Nonempty) :
    pull phi f T + pull phi f (T.image rev) = delta (pull phi f) T := by
  have he : (T.image rev).image f = rev (T.image f) := by
    rw [image_image,rev,image_image]
    exact image_congr (fun S hs => h.odd S (ht.legal S hs))
  rw [delta_pull,pull,pull,pull,he,rev_card,card_image_of_injective _ rev_inj]
  by_cases hh : (T.image f).card = T.card
  · simp only [hh,↓reduceIte]
    exact symmetry _ (h.usable ht).1 (hne.image f)
  · simp [hh]

end Labeling
end DSA.Join.Tucker
