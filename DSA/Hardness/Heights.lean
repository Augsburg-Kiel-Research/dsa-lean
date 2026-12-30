/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Reduction

@[expose] public section

/-!
# Distinct heights of the separating prefix

At the head stage there are seven possible coefficients. Each ordinary
round introduces exactly five more heights. In the new unit, the older
heights are multiples of three of size at least nine. Neither ten nor
eleven can coincide with such a height.
-/

namespace DSA.Hardness.Prefix
open Finset
open Spacing.Division (Kind size)
open Spacing.Division.Kind

def heights {J : Type} [Fintype J] (P : Prefix J) : Finset ℕ := univ.image P.height

@[simp] theorem mem_heights {J : Type} [Fintype J] {P : Prefix J} {x : ℕ} :
    x ∈ P.heights ↔ ∃ j, P.height j = x := by simp [heights]

private def initialUnits : Finset ℕ := {3,4,7,10,11,14,21}
private def newUnits : Finset ℕ := {3,4,7,10,11}

private def sizes : ℕ → ℕ → Finset ℕ
  | 0, a => initialUnits.image (fun k => k*a)
  | d+1, a => sizes d (3*a) ∪ newUnits.image (fun k => k*a)

private theorem sizes_form {d a x : ℕ} (hx : x ∈ sizes d a) :
    ∃ k i : ℕ, 3 ≤ k ∧ k ≤ 21 ∧ i ≤ d ∧ x = k*a*3^i := by
  induction d generalizing a with
  | zero =>
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    simp only [initialUnits, mem_insert, mem_singleton] at hk
    exact ⟨k,0,by omega,by omega,le_rfl,by simp⟩
  | succ d ih =>
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨k,i,hk,hk',hi,rfl⟩ := ih hx
      exact ⟨k,i+1,hk,hk',by omega,by rw [pow_succ]; ring⟩
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      simp only [newUnits, mem_insert, mem_singleton] at hk
      exact ⟨k,0,by omega,by omega,Nat.zero_le _,by simp⟩

private theorem sizes_card (d : ℕ) {a : ℕ} (ha : 0 < a) : (sizes d a).card = 5*d+7 := by
  induction d generalizing a with
  | zero =>
    have inj : Function.Injective (fun k : ℕ => k*a) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_right ha he
    rw [sizes, card_image_of_injective _ inj]
    decide
  | succ d ih =>
    have hd : Disjoint (sizes d (3*a)) (newUnits.image (fun k => k*a)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      obtain ⟨k,i,hk,_,_,rfl⟩ := sizes_form hx
      obtain ⟨j,hj,he⟩ := mem_image.mp hx'
      have h : j = 3*(k*3^i) := Nat.eq_of_mul_eq_mul_right ha (he.trans (by ring))
      have h₃ : 3 ≤ k*3^i := hk.trans (Nat.le_mul_of_pos_right _ (by positivity))
      simp only [newUnits, mem_insert, mem_singleton] at hj
      omega
    have inj : Function.Injective (fun k : ℕ => k*a) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_right ha he
    rw [sizes, card_union_of_disjoint hd, ih (by omega), card_image_of_injective _ inj,
      show newUnits.card = 5 by decide]
    omega

private theorem head_unit {h : ℕ} (j : Head.Timed.Id h) :
    Head.Timed.units j ∈ initialUnits := by
  rcases j with _ | (i | ⟨i,k⟩)
  · exact show 7 ∈ initialUnits by decide
  · exact show 14 ∈ initialUnits by decide
  · change size k ∈ initialUnits
    cases k <;> decide

private theorem piece_unit (k : Piece) : size k.val ∈ newUnits := by
  rcases k with ⟨k,hk⟩
  change size k ∈ newUnits
  cases k <;> first | contradiction | decide

private theorem build_sub (h d : ℕ) {a : ℕ} (ha : 0 < a) :
    (build h d a ha).P.heights ⊆ sizes d a := by
  induction d generalizing a with
  | zero =>
    intro x hx
    obtain ⟨j,rfl⟩ := mem_heights.mp hx
    exact mem_image.mpr ⟨_,head_unit j,rfl⟩
  | succ d ih =>
    let b := build h d (3*a) (by omega)
    change (grow b ha).P.heights ⊆ sizes d (3*a) ∪ newUnits.image (fun k => k*a)
    intro x hx
    obtain ⟨j,rfl⟩ := mem_heights.mp hx
    change b.P.Next at j
    rcases j with j | ⟨j,k⟩
    · exact mem_union_left _ (ih (by omega) (mem_heights.mpr ⟨j,rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨_,piece_unit k,rfl⟩)

private theorem sub_build {h : ℕ} (hh : 0 < h) (d : ℕ) {a : ℕ} (ha : 0 < a) :
    sizes d a ⊆ (build h d a ha).P.heights := by
  induction d generalizing a with
  | zero =>
    let i : Fin h := ⟨0,hh⟩
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    simp only [initialUnits, mem_insert, mem_singleton] at hk
    apply mem_heights.mpr
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Head.Timed.job i three,rfl⟩
    · exact ⟨Head.Timed.job i four,rfl⟩
    · exact ⟨Head.Timed.job i first,rfl⟩
    · exact ⟨Head.Timed.job i ten,rfl⟩
    · exact ⟨Head.Timed.job i eleven,rfl⟩
    · exact ⟨Head.Timed.due i,rfl⟩
    · exact ⟨Head.Timed.job i parent,rfl⟩
  | succ d ih =>
    let b := build h d (3*a) (by omega)
    intro x hx
    change x ∈ (grow b ha).P.heights
    apply mem_heights.mpr
    change ∃ j : b.P.Next, (b.P.extend ha).height j = x
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j,hj⟩ := mem_heights.mp (ih (by omega) hx)
      exact ⟨.inl j,hj⟩
    · have hpos : 0 < Fintype.card b.P.Last := by
        rw [show Fintype.card b.P.Last = length h d from (specification h d _).terminals,
          length]
        positivity
      obtain ⟨j⟩ := Fintype.card_pos_iff.mp hpos
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      simp only [newUnits, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact ⟨.inr (j,⟨three,by decide⟩),rfl⟩
      · exact ⟨.inr (j,⟨four,by decide⟩),rfl⟩
      · exact ⟨.inr (j,⟨first,by decide⟩),rfl⟩
      · exact ⟨.inr (j,⟨ten,by decide⟩),rfl⟩
      · exact ⟨.inr (j,⟨eleven,by decide⟩),rfl⟩

theorem build_height (h d : ℕ) {a : ℕ} (ha : 0 < a) (j : (build h d a ha).J) :
    ∃ k i : ℕ, 3 ≤ k ∧ k ≤ 21 ∧ i ≤ d ∧
      (build h d a ha).P.height j = k*a*3^i :=
  sizes_form (build_sub h d ha (mem_heights.mpr ⟨j,rfl⟩))

theorem build_min (h d : ℕ) {a : ℕ} (ha : 0 < a) (j : (build h d a ha).J) :
    3*a ≤ (build h d a ha).P.height j := by
  obtain ⟨k,i,hk,_,_,he⟩ := build_height h d ha j
  rw [he]
  exact (Nat.mul_le_mul_right a hk).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem build_distinct (h d : ℕ) {a : ℕ} (ha : 0 < a) :
    (build h d a ha).P.heights.card ≤ 5*d+7 :=
  (card_le_card (build_sub h d ha)).trans_eq (sizes_card d ha)

theorem build_distinct_exact {h : ℕ} (hh : 0 < h) (d : ℕ) {a : ℕ} (ha : 0 < a) :
    (build h d a ha).P.heights.card = 5*d+7 := by
  rw [Subset.antisymm (build_sub h d ha) (sub_build hh d ha), sizes_card d ha]

end DSA.Hardness.Prefix
