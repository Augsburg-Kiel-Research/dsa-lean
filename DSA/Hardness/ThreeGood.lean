/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.ThreeContacts
public import DSA.Hardness.ThreeBoundary
public import DSA.Hardness.ThreeRuns
public import DSA.Hardness.ThreeArrayPeak

@[expose] public section

/-!
# Good blocks of the timed array

Two retained walls inside an initial block must lie in different
final blocks. An intersection determines the row and column of its
unique wall. This also bounds the number of such walls by two.
-/

namespace DSA.Hardness.Three.Array
open Finset
open scoped Classical

variable {u D : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {y : Job u I → ℕ}

def Held (y : Job u I → ℕ) (R : Finset (Cell u)) :=
  ∀ c ∈ R, ∃ (i : Block u) (j : Long u), i.1 = c.1 ∧ j.val.1 = c.2 ∧
    (y (initial i) ≤ y (wall c) ∧ y (wall c)+5 ≤ y (initial i)+32) ∧
    (y (final j) ≤ y (wall c) ∧ y (wall c)+5 ≤ y (final j)+32)

variable {R : Finset (Cell u)} (hp : (tape u hu S).Packed y (64*u^2+D)) (ok : Held y R)
local notation "x" => (y ∘ initial)
local notation "w" => (y ∘ wall)
local notation "z" => (y ∘ final)

include hp ok

private theorem Held.in_block {c : Cell u} {i : Block u} (hr : c ∈ R)
    (met : ¬ Spacing.Separate (w c) 5 (x i) 32) :
    c ∈ inside x w R i ∧ i.1 = c.1 ∧
      ∃ j : Long u, j.val.1 = c.2 ∧ z j ≤ w c ∧ w c+5 ≤ z j+32 := by
  obtain ⟨k,j,hk,hj,hi,hf⟩ := ok c hr
  have eq : k = i := by
    by_contra e
    have := initial_apart hp e
    unfold Spacing.Separate at *
    simp only [Function.comp_apply] at met
    omega
  subst k
  exact ⟨mem_filter.mpr ⟨hr,hi⟩,hk,j,hj,hf⟩

private theorem Held.locate {c : Cell u} {i : Block u} (hc : c ∈ inside x w R i) :
    i.1 = c.1 ∧ ∃ j : Long u, j.val.1 = c.2 ∧ z j ≤ w c ∧ w c+5 ≤ z j+32 := by
  obtain ⟨hr,h₁,h₂⟩ := mem_filter.mp hc
  exact (ok.in_block hp hr (i := i) (by unfold Spacing.Separate; omega)).2

theorem Held.few (i : Block u) : (inside x w R i).card ≤ 2 := by
  have sub : inside x w R i ⊆ (hits y i).image (fun j => (i.1,j.val.1)) := by
    intro c hc
    obtain ⟨e,j,f,lo,hi⟩ := ok.locate hp hc
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext e f⟩
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hc
    simp only [Function.comp_apply] at *
    unfold Spacing.Separate
    omega
  exact (card_le_card sub).trans (card_image_le.trans (meet_le_two z
    (fun _ _ h => long_apart hp h) (p := x i) (by decide : 32 ≤ 32)
    _ (fun _ hj => (mem_filter.mp hj).2)))

structure CutAt (y : Job u I → ℕ) (i : Block u) (l r δ : ℕ) : Prop where
  left : l ∈ wallSet y
  right : r ∈ wallSet y
  in_block : y (initial i) ≤ l ∧ r+5 ≤ y (initial i)+32
  clear : ∀ b ∈ wallSet y, b = l ∨ b = r ∨ Spacing.Separate b 5 (y (initial i)) 32
  cut : l+5 ≤ y (initial i)+δ ∧ y (initial i)+δ ≤ r
  ends : ∃ a b : Long u, y (final b) = y (final a)+32 ∧ δ = y (final b) - y (initial i) ∧
    y (initial i)+5 ≤ y (final b) ∧ y (final b)+5 ≤ y (initial i)+32

private theorem Held.make_cut {i : Block u} {a b : Cell u} (ne : a ≠ b)
    (pair : inside x w R i = {a,b}) (ord : w a + 5 ≤ w b)
    (sep : ∀ c, c ∉ R → Spacing.Separate (w c) 5 (x i) 32)
    (cov : ∀ p ∈ Ico (x i) (x i+32), ∃ j, p ∈ Ico (z j) (z j+32)) :
    ∃ l r δ, CutAt y i l r δ := by
  have ha : a ∈ inside x w R i := by rw [pair]; simp
  have hb : b ∈ inside x w R i := by rw [pair]; simp
  obtain ⟨ea,j,fj,hj⟩ := ok.locate hp ha
  obtain ⟨eb,k,fk,hk⟩ := ok.locate hp hb
  have jk : j ≠ k := by
    rintro rfl
    exact ne (Prod.ext (ea.symm.trans eb) (fj.symm.trans fk))
  have hl := (mem_filter.mp ha).2.1
  have hr := (mem_filter.mp hb).2.2
  have e := Boundary.adjacent z (fun _ _ h => long_apart hp h) hl ord hr jk hj hk cov
  obtain ⟨cut,pos⟩ := Boundary.cut z e hl hr hj hk
  refine ⟨w a,w b,z k-x i,mem_image_of_mem _ (mem_univ a),mem_image_of_mem _ (mem_univ b),
    ⟨hl,hr⟩,?_,cut,j,k,e,rfl,pos⟩
  intro t ht
  obtain ⟨c,_,rfl⟩ := mem_image.mp ht
  by_cases met : Spacing.Separate (w c) 5 (x i) 32
  · exact .inr (.inr met)
  have hc := (ok.in_block hp (by by_contra hn; exact met (sep c hn)) met).1
  rw [pair,mem_insert,mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)

theorem Held.blocks (lost : (univ \ R).card ≤ 2*(4*u*D+32)) :
    ∃ good l r δ, Blocks (2*u^2) D (wallSet y) good x l r δ ∧
      2*u^2-good.card ≤ 6*(4*u*D+32)+D+32 := by
  have top (i : Block u) : x i + 32 ≤ 32*(2*u^2)+D := by
    rw [← Nat.mul_assoc]
    exact hp.top_nat (initial i)
  have hole := final_uncovered hp
  rw [show 64*u^2 = 32*(2*u^2) by ring] at hole
  obtain ⟨good,loss,valid⟩ := good_count x w z R (block_card u) (cell_card u)
    (fun _ _ h => initial_apart hp h) lost (fun c hc => by
      obtain ⟨i,_,_,_,hi,_⟩ := ok c hc
      exact ⟨i,mem_filter.mpr ⟨hc,hi⟩⟩) (ok.few hp) top hole
  have cut (i) (hi : i ∈ good) : ∃ l r δ, CutAt y i l r δ := by
    obtain ⟨two,sep,cov⟩ := valid i hi
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp two
    rcases wall_apart hp ne with ha | hb
    · exact ok.make_cut hp ne eq ha sep cov
    · rw [pair_comm] at eq
      exact ok.make_cut hp ne.symm eq hb sep cov
  choose! l r δ spec using cut
  refine ⟨good,l,r,δ,⟨block_card u,top,fun _ _ h => initial_apart hp h,
    fun i hi => (spec i hi).left,fun i hi => (spec i hi).right,
    fun i hi => (spec i hi).in_block,fun i hi => (spec i hi).clear,
    fun i hi => (spec i hi).cut,?_⟩,loss⟩
  intro i hi j hj touch
  obtain ⟨a,b,e,di,pos⟩ := (spec i hi).ends
  obtain ⟨a',b',e',dj,pos'⟩ := (spec j hj).ends
  rw [di,dj]
  exact Boundary.same z (fun _ _ h => long_apart hp h) e pos e' pos' touch

end DSA.Hardness.Three.Array
