/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridTime

@[expose] public section

/-!
## Exact loads in the rows and columns

At a row event each departing block is replaced by one parent and
two walls. Column events combine two walls and two new jobs into a
block. In the first column two short jobs substitute for a block.
-/

namespace DSA.Hardness.Grid
open Finset

variable {u a : ℕ} {I : Type} {S : Prefix I}
  (hu : 0 < u) (ha : 0 < a) (P : Middle u a S)

private def mass (t : ℕ) (j : Job u I) :=
  if (tape hu ha P).Active j t then height a S j else 0

private theorem balance (a : ℕ) (p : Row u → Prop) [DecidablePred p] :
    (∑ b : Block u, if p b.1 then 2*a else 0) +
      (∑ c : Cell u, if p c.1 then 0 else a) = 2*(2*u^2)*a := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  have each (r : Row u) :
      (∑ _ : Fin u, if p r then 2*a else 0) +
        (∑ _ : Row u, if p r then 0 else a) = 2*u*a := by
    by_cases h : p r <;> simp [h, Row, Three.Array.Row]
    ring
  simp only [each, sum_const, card_univ, Three.Array.Row, Fintype.card_fin, smul_eq_mul]
  ring

variable [Fintype I]

include hu in
theorem job_card : Fintype.card (Job u I) = Fintype.card I + 6*(2*u^2)+1 := by
  unfold Job
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sum, Fintype.card_bool, block_card, cell_card, long_card hu]
  have : 0 < u^2 := by positivity
  omega

private theorem expand_load (t : ℕ) :
    (tape hu ha P).input.load t =
    (( (∑ b, mass hu ha P t (initial b)) +
       (∑ c, mass hu ha P t (wall c)) +
       (∑ i, mass hu ha P t (test i)) +
       (∑ c, mass hu ha P t (late c)) +
       (∑ b, mass hu ha P t (final b)) +
       (∑ k, mass hu ha P t (edge k)) : ℕ) : ℚ) := by
  rw [Prefix.load_nat]
  simp only [Instance.live, sum_filter, Prefix.active_iff, Fintype.sum_sum_type, add_assoc]
  rfl

private theorem early_sum (t : ℕ) (ht : t ≤ 2*u) :
    (∑ i, mass hu ha P t (test i)) =
    ∑ b : Block u, if t ≤ b.1.val then 0 else 2*a := by
  let f (i : I) := mass hu ha P t (test i)
  have no (i : I) (h : S.start i ≠ 0) : f i = 0 :=
    ite_eq_right (fun act => h (early_test hu ha P i t ht act))
  have sub : ∑ i, f i = ∑ i : {i : I // S.start i = 0}, f i.val := by
    rw [← sum_subtype (univ.filter (fun i => S.start i = 0)) (fun i => by simp) f]
    exact (sum_subset (filter_subset _ _) (fun i _ h => no i (by simpa using h))).symm
  rw [show (∑ i, mass hu ha P t (test i)) = ∑ i, f i from rfl, sub,
    ← Equiv.sum_comp P.parent (fun i => f i.val)]
  apply sum_congr rfl
  intro b _
  unfold f mass
  simp only [parent_active hu ha P b t ht]
  change (if b.1.val < t then S.height (P.parent b).val else 0) = _
  rw [P.size]
  split_ifs <;> omega

theorem rows_full (t : ℕ) (ht : t ≤ 2*u) :
    (tape hu ha P).input.load t = ((4*(2*u^2)*a : ℕ) : ℚ) := by
  let z := mass hu ha P t
  have early : t < afterTests u S := by unfold afterTests; omega
  have hi (b : Block u) : z (initial b) = if t ≤ b.1.val then 4*a else 0 := by
    unfold z mass
    simp only [initial_active]
    rfl
  have hw (c : Cell u) : z (wall c) = if t ≤ c.1.val then 0 else a := by
    unfold z mass
    simp only [wall_active]
    change (if c.1.val < t ∧ t ≤ afterTests u S + c.2.val then a else 0) = _
    split_ifs <;> omega
  have late0 (c : Cell u) : z (late c) = 0 :=
    ite_eq_right (fun act => early.not_ge act.1)
  have final0 (b : Long u) : z (final b) = 0 := by
    apply ite_eq_right
    intro act
    have le : afterTests u S + b.val.1.val + 1 ≤ t := act.1
    omega
  have edge0 (k : Bool) : z (edge k) = 0 := by
    apply ite_eq_right
    intro act
    have le : afterTests u S+1 ≤ t := act.1
    omega
  rw [expand_load, Nat.cast_inj, early_sum hu ha P t ht]
  simp only [show mass hu ha P t = z from rfl, hi,hw,late0,final0,edge0,sum_const_zero,add_zero]
  have pair (b : Block u) :
      (if t ≤ b.1.val then 4*a else 0) + (if t ≤ b.1.val then 0 else 2*a) =
      2*a + (if t ≤ b.1.val then 2*a else 0) := by split <;> omega
  rw [add_right_comm, ← sum_add_distrib]
  simp only [pair]
  rw [sum_add_distrib, add_assoc, balance a (fun r : Row u => t ≤ r.val), sum_const, card_univ, block_card, smul_eq_mul]
  ring

omit [Fintype I] in
private theorem final_sum (t : ℕ) (ht : t ≤ 2*u) :
    (∑ b, mass hu ha P (afterTests u S+t) (final b)) +
      (∑ k, mass hu ha P (afterTests u S+t) (edge k)) =
    ∑ b : Block u, if b.1.val < t then 4*a else 0 := by
  let f (b : Block u) : ℕ := if b.1.val < t then 4*a else 0
  have large (b : Long u) : mass hu ha P (afterTests u S+t) (final b) = f b.val := by
    unfold mass f
    simp only [final_active]
    change (if _ then 4*a else 0) = _
    split_ifs <;> first | rfl | omega
  have small : (∑ k, mass hu ha P (afterTests u S+t) (edge k)) = f (corner hu) := by
    rw [Fintype.sum_bool]
    unfold mass f
    simp only [edge_active]
    change (if _ then 2*a else 0) + (if _ then 2*a else 0) = if 0 < t then 4*a else 0
    split_ifs <;> first | omega | ring
  rw [small, sum_congr rfl (fun b _ => large b)]
  rw [← sum_subtype (univ.erase (corner hu)) (noncorner hu) f]
  exact sum_erase_add _ f (mem_univ _)

theorem columns_full (t : ℕ) (ht : t ≤ 2*u) :
    (tape hu ha P).input.load (afterTests u S + t : ℕ) = ((4*(2*u^2)*a : ℕ) : ℚ) := by
  let z := mass hu ha P (afterTests u S+t)
  have past : 2*u < afterTests u S+t := by unfold afterTests; omega
  have hi (b : Block u) : z (initial b) = 0 := by
    apply ite_eq_right
    intro act
    have := (initial_active hu ha P b _).mp act
    omega
  have test0 (i : I) : z (test i) = 0 := by
    apply ite_eq_right
    intro act
    have le : afterTests u S + t < 2*u + S.stop i := act.2
    have := S.endBy i
    unfold afterTests at le
    omega
  have pair (c : Cell u) :
      z (wall c) + z (late c) = if c.2.val < t then 0 else 2*a := by
    unfold z mass
    simp only [wall_active, late_active]
    change (if _ then a else 0) + (if _ then a else 0) = _
    split_ifs <;> omega
  rw [expand_load, Nat.cast_inj, add_assoc _ (∑ b, mass hu ha P _ (final b)),
    final_sum hu ha P t ht]
  simp only [show mass hu ha P (afterTests u S+t) = z from rfl, hi,test0,
    sum_const_zero,add_zero,zero_add]
  rw [← sum_add_distrib, add_comm]
  simp only [pair]
  have swap := Equiv.sum_comp (Equiv.prodComm (Row u) (Row u))
    (fun c => if c.2.val < t then 0 else 2*a)
  rw [← swap]
  have h := balance (2*a) (fun r : Row u => r.val < t)
  rw [show 2*(2*a) = 4*a by ring, show 2*(2*u^2)*(2*a) = 4*(2*u^2)*a by ring] at h
  exact h

end DSA.Hardness.Grid
