/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Parity on finite simplices

A cochain is evaluated on all finite subsets. Repeated labels have
value zero when a cochain is pulled back. Deleting one vertex commutes
with pullback. Over two elements, deleting two vertices gives zero.
-/

namespace DSA.Join.Tucker
open Finset

abbrev Bit := ZMod 2
abbrev Cochain (α : Type) := Finset α → Bit

theorem twice (b : Bit) : b + b = 0 := by
  rw [← two_mul,show (2 : Bit) = 0 by decide,zero_mul]

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def delta (f : Cochain α) (S : Finset α) := ∑ x ∈ S, f (S.erase x)

theorem delta_insert (f : Cochain α) {S : Finset α} {x : α} (hx : x ∉ S) :
    delta f (insert x S) = f S + delta (fun U => f (insert x U)) S := by
  rw [delta,sum_insert hx,erase_insert hx]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [erase_insert_of_ne (show x ≠ y by rintro rfl; exact hx hy)]

theorem square_zero (f : Cochain α) (S : Finset α) : delta (delta f) S = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [delta]
  | @insert x S hx ih =>
    rw [delta_insert _ hx]
    have he : delta (fun U => delta f (insert x U)) S =
        delta f S + delta (delta (fun U => f (insert x U))) S := by
      unfold delta
      rw [← sum_add_distrib]
      exact sum_congr rfl fun y _ => delta_insert f (fun h => hx (mem_of_mem_erase h))
    rw [he,ih,add_zero,twice]

def pull (f : Cochain β) (g : α → β) (S : Finset α) : Bit :=
  if (S.image g).card = S.card then f (S.image g) else 0

theorem image_same {g : α → β} {S : Finset α} {x y : α}
    (hy : y ∈ S) (hne : x ≠ y) (he : g x = g y) :
    (S.erase x).image g = S.image g := by
  apply Subset.antisymm (image_mono g (erase_subset _ _))
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  by_cases h : i = x
  · subst i
    exact mem_image.mpr ⟨y,mem_erase.mpr ⟨hne.symm,hy⟩,he.symm⟩
  · exact mem_image_of_mem _ (mem_erase.mpr ⟨h,hi⟩)

omit [DecidableEq α] in
theorem repeated {g : α → β} {S : Finset α} {x y : α}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (he : g x = g y) (f : Cochain β) :
    pull f g S = 0 := by
  have hn : (S.image g).card ≠ S.card := fun h =>
    hne (card_image_iff.mp h hx hy he)
  exact ite_eq_right hn

theorem delta_pull (f : Cochain β) (g : α → β) (S : Finset α) :
    delta (pull f g) S = pull (delta f) g S := by
  by_cases hi : Set.InjOn g S
  · rw [pull,ite_eq_left (card_image_iff.mpr hi),delta,delta,sum_image hi]
    apply sum_congr rfl
    intro x hx
    have hu : Set.InjOn g (S.erase x) := hi.mono (erase_subset _ _)
    have he : (S.erase x).image g = (S.image g).erase (g x) := by
      ext z
      simp only [mem_image,mem_erase]
      constructor
      · rintro ⟨y,⟨hy,hs⟩,rfl⟩
        exact ⟨fun h => hy (hi hs hx h),y,hs,rfl⟩
      · rintro ⟨hn,y,hy,rfl⟩
        exact ⟨y,⟨fun h => hn (congrArg g h),hy⟩,rfl⟩
    rw [pull,ite_eq_left (card_image_iff.mpr hu),he]
  · unfold Set.InjOn at hi
    push Not at hi
    obtain ⟨x,hx,y,hy,he,hn⟩ := hi
    change x ∈ S at hx
    change y ∈ S at hy
    have hyv : y ∈ S.erase x := mem_erase.mpr ⟨hn.symm,hy⟩
    have hxy : pull f g (S.erase x) = pull f g (S.erase y) := by
      rw [pull,pull,image_same hy hn he,image_same hx hn.symm he.symm,
        card_erase_of_mem hx,card_erase_of_mem hy]
    rw [repeated hx hy hn he,delta,← add_sum_erase _ _ hx,← add_sum_erase _ _ hyv]
    rw [hxy,← add_assoc,twice,zero_add]
    apply sum_eq_zero
    intro z hz
    obtain ⟨hzy,hzx,hz⟩ := mem_erase.mp hz |>.imp_right mem_erase.mp
    exact repeated (mem_erase.mpr ⟨hzx.symm,hx⟩) (mem_erase.mpr ⟨hzy.symm,hy⟩) hn he f

end DSA.Join.Tucker
