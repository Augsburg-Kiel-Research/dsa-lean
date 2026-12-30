/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.ThreeMismatch
public import DSA.Hardness.ThreeGoodCount

@[expose] public section

/-!
# Counting intersections of the two systems of blocks

The endpoints of a wall may lie in different blocks. For each
surviving wall we record every pair of blocks that covers one of
its positions. These sets of pairs are disjoint because each
intersection determines the labels of its row and column.
-/

namespace DSA.Hardness.Three.Array
open Finset
open scoped Classical

variable {u D : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {y : Job u I → ℕ}

noncomputable def contacts (y : Job u I → ℕ) (c : Cell u) : Finset (Block u × Long u) :=
  univ.filter fun p => p.1.1 = c.1 ∧ p.2.val.1 = c.2 ∧
    ∃ t ∈ Ico (y (wall c)) (y (wall c)+5),
      t ∈ Ico (y (initial p.1)) (y (initial p.1)+32) ∧
      t ∈ Ico (y (final p.2)) (y (final p.2)+32)

theorem disjoint_contacts {a b : Cell u} (ne : a ≠ b) :
    Disjoint (contacts y a) (contacts y b) := by
  refine disjoint_left.mpr fun p ha hb => ne ?_
  obtain ⟨_,ea,fa,_⟩ := mem_filter.mp ha
  obtain ⟨_,eb,fb,_⟩ := mem_filter.mp hb
  exact Prod.ext (ea.symm.trans eb) (fa.symm.trans fb)

noncomputable def hits (y : Job u I → ℕ) (i : Block u) :=
  univ.filter fun j : Long u => ¬ Spacing.Separate (y (initial i)) 32 (y (final j)) 32

theorem limit_contacts (hp : (tape u hu S).Packed y (64*u^2+D)) (A : Finset (Cell u)) :
    ∑ c ∈ A, (contacts y c).card ≤ 2*(2*u^2) := by
  let f (i : Block u) := (hits y i).image (Prod.mk i)
  have bd (i : Block u) : (f i).card ≤ 2 :=
    card_image_le.trans (meet_le_two (fun j => y (final j))
      (fun _ _ h => long_apart hp h) (p := y (initial i)) (by decide : 32 ≤ 32)
      (hits y i) (fun _ hj => (mem_filter.mp hj).2))
  have sub : A.biUnion (contacts y) ⊆ univ.biUnion f := by
    rintro ⟨i,j⟩ h
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
    obtain ⟨_,_,_,t,_,ht,hj⟩ := mem_filter.mp hc
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
    have := mem_Ico.mp ht
    have := mem_Ico.mp hj
    unfold Spacing.Separate
    dsimp only at *
    omega
  rw [← card_biUnion (s := A) (t := contacts y) (fun _ _ _ _ e => disjoint_contacts e)]
  refine (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (fun i _ => bd i)).trans ?_))
  rw [sum_const,card_univ,block_card,smul_eq_mul,Nat.mul_comm]

private theorem singles {A : Finset (Cell u)} (loss : (univ \ A).card ≤ 4*u*D+32)
    (pos : ∀ c ∈ A, (contacts y c).Nonempty)
    (limit : ∑ c ∈ A, (contacts y c).card ≤ 2*(2*u^2)) :
    (univ \ A.filter (fun c => (contacts y c).card = 1)).card ≤ 2*(4*u*D+32) := by
  have lower : (∑ c ∈ A, (2:ℕ)) ≤
      ∑ c ∈ A, ((contacts y c).card + if (contacts y c).card = 1 then 1 else 0) := by
    refine sum_le_sum (fun c hc => ?_)
    have := card_pos.mpr (pos c hc)
    split <;> omega
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    Nat.mul_one] at lower
  rw [card_sdiff_of_subset (subset_univ _),card_univ,cell_card] at loss ⊢
  omega

variable [Fintype I]

theorem retained (hp : (tape u hu S).Packed y (64*u^2+D)) :
    ∃ R : Finset (Cell u), (univ \ R).card ≤ 2*(4*u*D+32) ∧
      ∀ c ∈ R, ∃ (i : Block u) (j : Long u), i.1 = c.1 ∧ j.val.1 = c.2 ∧
        (y (initial i) ≤ y (wall c) ∧ y (wall c)+5 ≤ y (initial i)+32) ∧
        (y (final j) ≤ y (wall c) ∧ y (wall c)+5 ≤ y (final j)+32) := by
  obtain ⟨A,loss,covered⟩ := mismatch hp
  have at_pos (c : Cell u) (hc : c ∈ A) (t : ℕ) (ht : t ∈ Ico (y (wall c)) (y (wall c)+5)) :
      ∃ p ∈ contacts y c, t ∈ Ico (y (initial p.1)) (y (initial p.1)+32) ∧
        t ∈ Ico (y (final p.2)) (y (final p.2)+32) := by
    obtain ⟨⟨i,hi,ti⟩,j,hj,tj⟩ := covered c hc t ht
    exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hi,hj,t,ht,ti,tj⟩,ti,tj⟩
  have pos (c : Cell u) (hc : c ∈ A) : (contacts y c).Nonempty := by
    obtain ⟨p,hp',_⟩ := at_pos c hc (y (wall c)) (mem_Ico.mpr (by omega))
    exact ⟨p,hp'⟩
  refine ⟨_,singles loss pos (limit_contacts hp A),?_⟩
  intro c hc
  obtain ⟨ca,sing⟩ := mem_filter.mp hc
  obtain ⟨⟨i,j⟩,eq⟩ := card_eq_one.mp sing
  have member : (i,j) ∈ contacts y c := eq.symm ▸ mem_singleton_self _
  obtain ⟨_,hi,hj,_⟩ := mem_filter.mp member
  have at_both (t : ℕ) (ht : t ∈ Ico (y (wall c)) (y (wall c)+5)) :
      (y (initial i) ≤ t ∧ t < y (initial i)+32) ∧
      (y (final j) ≤ t ∧ t < y (final j)+32) := by
    obtain ⟨p,mem,l,r⟩ := at_pos c ca t ht
    rw [eq,mem_singleton] at mem
    subst p
    exact ⟨mem_Ico.mp l,mem_Ico.mp r⟩
  refine ⟨i,j,hi,hj,?_⟩
  have := at_both (y (wall c)) (mem_Ico.mpr (by omega))
  have := at_both (y (wall c)+4) (mem_Ico.mpr (by omega))
  omega

end DSA.Hardness.Three.Array
