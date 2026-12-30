/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeArrayTime

@[expose] public section

/-!
## Exact loads around the test interval

Every row exchanges u blocks of size 32 for 2u triples of total size
16 each. Column events implement the reverse exchange. At column zero
six small jobs take the place of one of the final blocks.
-/

namespace DSA.Hardness.Three.Array
open Finset

variable {u : ℕ} {I : Type} (S : Prefix I) (hu : 0 < u)

def corner : Block u := (⟨0,by omega⟩,⟨0,hu⟩)

theorem noncorner (b : Block u) :
    b ∈ univ.erase (corner hu) ↔ b.1.val ≠ 0 ∨ b.2.val ≠ 0 := by
  simp only [mem_erase, mem_univ, and_true]
  constructor
  · intro h
    by_contra! e
    exact h (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
  · rintro e rfl
    simp [corner] at e

theorem block_card (u : ℕ) : Fintype.card (Block u) = 2*u^2 := by
  simp only [Block, Row, Fintype.card_prod, Fintype.card_fin]
  ring

theorem cell_card (u : ℕ) : Fintype.card (Cell u) = 2*(2*u^2) := by
  simp only [Cell, Row, Fintype.card_prod, Fintype.card_fin]
  ring

include hu in
theorem long_card : Fintype.card (Long u) = 2*u^2-1 := by
  have ee : univ.filter (fun b : Block u => b.1.val ≠ 0 ∨ b.2.val ≠ 0) = univ.erase (corner hu) := by
    ext b
    rw [noncorner,mem_filter]
    simp only [mem_univ,true_and]
  unfold Long
  rw [Fintype.card_subtype, ee]
  rw [card_erase_of_mem (mem_univ _), card_univ, block_card]

private def mass (t : ℕ) (j : Job u I) :=
  if (tape u hu S).Active j t then height u S j else 0

private theorem balance (p : Row u → Prop) [DecidablePred p] :
    (∑ b : Block u, if p b.1 then 32 else 0) +
      (∑ c : Cell u, if p c.1 then 0 else 16) = 32*(2*u^2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  have each (r : Row u) :
      (∑ _ : Fin u, if p r then 32 else 0) +
        (∑ _ : Row u, if p r then 0 else 16) = 32*u := by
    by_cases h : p r <;> simp [h, Row] <;> omega
  simp only [each, sum_const, card_univ, Row, Fintype.card_fin, smul_eq_mul]
  ring

variable [Fintype I]

include hu in
theorem job_card : Fintype.card (Job u I) = Fintype.card I + 12*(2*u^2)+5 := by
  simp only [Job, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    long_card hu]
  rw [show 2*u*u = 2*u^2 by ring, show 2*u*(2*u) = 2*(2*u^2) by ring]
  have : 0 < u^2 := by positivity
  omega

private theorem expand_load (t : ℕ) :
    (tape u hu S).input.load t =
    (( (∑ b, mass S hu t (initial b)) +
       (∑ c, mass S hu t (wall c)) +
       (∑ c, ∑ k, mass S hu t (temp (c,k))) +
       (∑ i, mass S hu t (test i)) +
       (∑ c, ∑ k, mass S hu t (late (c,k))) +
       (∑ b, mass S hu t (final b)) +
       (∑ x, mass S hu t (edge x)) : ℕ) : ℚ) := by
  rw [Prefix.load_nat]
  simp only [Instance.live, sum_filter, Prefix.active_iff, Fintype.sum_sum_type, add_assoc,
    Fintype.sum_prod_type]
  rfl

theorem rows_full (t : ℕ) (ht : t ≤ 2*u) :
    (tape u hu S).input.load t = ((32*(2*u^2) : ℕ) : ℚ) := by
  let z := mass S hu t
  have early : t < afterTests u S := by unfold afterTests beginTests; omega
  have hi (b : Block u) : z (initial b) = if t ≤ b.1.val then 32 else 0 := by
    unfold z mass
    simp only [initial_active]
    rfl
  have pair (c : Cell u) :
      z (wall c) + ∑ k, z (temp (c,k)) = if t ≤ c.1.val then 0 else 16 := by
    rw [Fintype.sum_bool]
    unfold z mass
    simp only [wall_active, temp_active]
    change (if c.1.val < t ∧ t ≤ afterTests u S + c.2.val then 5 else 0) +
      ((if c.1.val < t ∧ t ≤ 2*u then 6 else 0) +
        (if c.1.val < t ∧ t ≤ 2*u then 5 else 0)) = _
    split_ifs <;> omega
  have test0 (i : I) : z (test i) = 0 := by
    apply ite_eq_right
    intro act
    have le : 2*u+1 + S.start i ≤ t := act.1
    omega
  have late0 (x : Cell u × Bool) : z (late x) = 0 :=
    ite_eq_right (fun act => early.not_ge act.1)
  have final0 (b : Long u) : z (final b) = 0 := by
    apply ite_eq_right
    intro act
    have le : afterTests u S + b.val.1.val + 1 ≤ t := act.1
    omega
  have edge0 (x : Bool × Fin 3) : z (edge x) = 0 := by
    apply ite_eq_right
    intro act
    have le : afterTests u S+1 ≤ t := act.1
    omega
  rw [expand_load, Nat.cast_inj]
  simp only [show mass S hu t = z from rfl, hi,test0,late0,final0,edge0,sum_const_zero,add_zero]
  rw [add_assoc, ← sum_add_distrib]
  simp only [pair]
  exact balance (fun r => t ≤ r.val)

omit [Fintype I] in
private theorem final_sum (t : ℕ) (ht : t ≤ 2*u) :
    (∑ b, mass S hu (afterTests u S+t) (final b)) +
      (∑ x, mass S hu (afterTests u S+t) (edge x)) =
    ∑ b : Block u, if b.1.val < t then 32 else 0 := by
  let f (b : Block u) : ℕ := if b.1.val < t then 32 else 0
  have large (b : Long u) : mass S hu (afterTests u S+t) (final b) = f b.val := by
    unfold mass f
    simp only [final_active]
    change (if _ then 32 else 0) = _
    split_ifs <;> omega
  have small : (∑ x, mass S hu (afterTests u S+t) (edge x)) = f (corner hu) := by
    have one (x : Bool × Fin 3) : mass S hu (afterTests u S+t) (edge x) =
        if 0 < t then edgeSize x.2 else 0 := by
      unfold mass
      simp only [edge_active]
      change (if _ then edgeSize x.2 else 0) = _
      split_ifs <;> omega
    simp only [one, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three]
    by_cases h : 0 < t
    · simp only [ite_eq_left h]
      change 32 = if 0 < t then 32 else 0
      rw [ite_eq_left h]
    · simp [h,f,corner]
  rw [small, sum_congr rfl (fun b _ => large b)]
  rw [← sum_subtype (univ.erase (corner hu)) (noncorner hu) f]
  exact sum_erase_add _ f (mem_univ _)

theorem columns_full (t : ℕ) (ht : t ≤ 2*u) :
    (tape u hu S).input.load (afterTests u S + t : ℕ) = ((32*(2*u^2) : ℕ) : ℚ) := by
  let z := mass S hu (afterTests u S+t)
  have past : 2*u < afterTests u S+t := by unfold afterTests beginTests; omega
  have hi (b : Block u) : z (initial b) = 0 := by
    apply ite_eq_right
    intro act
    have := (initial_active S hu b _).mp act
    omega
  have temp0 (x : Cell u × Bool) : z (temp x) = 0 := by
    apply ite_eq_right
    intro act
    exact past.not_ge ((temp_active S hu x _).mp act).2
  have test0 (i : I) : z (test i) = 0 := by
    apply ite_eq_right
    intro act
    have le : afterTests u S + t < beginTests u + S.stop i := act.2
    have := S.endBy i
    unfold afterTests at le
    omega
  have pair (c : Cell u) :
      z (wall c) + ∑ k, z (late (c,k)) = if c.2.val < t then 0 else 16 := by
    rw [Fintype.sum_bool]
    unfold z mass
    simp only [wall_active, late_active]
    let a := afterTests u S
    change (if c.1.val < a+t ∧ a+t ≤ a + c.2.val then 5 else 0) +
      ((if a ≤ a+t ∧ a+t ≤ a+c.2.val then 6 else 0) +
        (if a ≤ a+t ∧ a+t ≤ a+c.2.val then 5 else 0)) = _
    split_ifs <;> omega
  rw [expand_load, Nat.cast_inj, add_assoc _ (∑ b, mass S hu _ (final b)),
    final_sum S hu t ht]
  simp only [show mass S hu (afterTests u S+t) = z from rfl, hi,temp0,test0,
    sum_const_zero,add_zero,zero_add]
  rw [← sum_add_distrib, add_comm]
  simp only [pair]
  have swap := Equiv.sum_comp (Equiv.prodComm (Row u) (Row u))
    (fun c => if c.2.val < t then (0 : ℕ) else 16)
  rw [← swap]
  exact balance (fun r => r.val < t)

end DSA.Hardness.Three.Array
