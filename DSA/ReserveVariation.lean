/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import DSA.Basic
public import DSA.ReserveBoundaries

/-!
# Variation of earlier envelopes in one copy

An earlier request that touches the copy meets its first or last slot.
For each address atom the first population can disappear only once and
the second can appear only once. The proof weights these two changes by
the atom width. Thus the bound depends only on the number of grids.
-/

@[expose] public section

namespace DSA.Reserve.Variation

open Finset

variable {ι : Type} {A K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m n : ℕ}

def change (w : K) (l r : Bool) : K := if l = r then 0 else w

def potential (w : K) (l r : Bool) : K := (if l then w else 0) + (if r then 0 else w)

theorem one_step {w : K} (hw : 0 ≤ w) {l r l' r' : Bool}
    (hl : l' → l) (hr : r → r') :
    change w (l || r) (l' || r') + potential w l' r' ≤ potential w l r := by
  cases l <;> cases r <;> cases l' <;> cases r' <;>
    simp [potential,change] at * <;> linarith

theorem two_changes {w : K} (hw : 0 ≤ w) (l r : ℕ → Bool)
    (hl : ∀ i < n, l (i+1) → l i) (hr : ∀ i < n, r i → r (i+1)) :
    ∑ i ∈ range n, change w (l i || r i) (l (i+1) || r (i+1)) ≤ 2*w := by
  have claim (j : ℕ) (hj : j ≤ n) :
      (∑ i ∈ range j, change w (l i || r i) (l (i+1) || r (i+1))) +
        potential w (l j) (r j) ≤ 2*w := by
    induction j with
    | zero =>
      cases h : l 0 <;> cases h' : r 0 <;> simp [potential] <;> linarith
    | succ i ih =>
      rw [sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (one_step hw (hl i hj) (hr i hj))).trans
        (ih (Nat.le_of_succ_le hj))
  have hpos : 0 ≤ potential w (l n) (r n) := by
    unfold potential
    split_ifs <;> linarith
  exact (le_add_of_nonneg_right hpos).trans (claim n le_rfl)

structure Copy (ι : Type) (A : Type*) (m n : ℕ) where
  jobs : Instance ι
  earlier : Finset ι
  time : ℕ → ℚ
  monotone : Monotone time
  hit : Fin m → A → ι → Bool
  endpoint : ∀ j ∈ earlier, ∀ i ≤ n, jobs.Active j (time i) →
    jobs.Active j (time 0) ∨ jobs.Active j (time n)

namespace Copy

variable (C : Copy ι A m n)

def atEnd (b : ℕ) (g : Fin m) (x : A) (i : ℕ) :=
  decide (∃ j ∈ C.earlier, (C.hit g x j ∧ C.jobs.Active j (C.time b)) ∧ C.jobs.Active j (C.time i))

def occupied (g : Fin m) (x : A) (i : ℕ) :=
  decide (∃ j ∈ C.earlier, C.hit g x j ∧ C.jobs.Active j (C.time i))

theorem split (g : Fin m) (x : A) {i : ℕ} (hi : i ≤ n) :
    C.occupied g x i = (C.atEnd 0 g x i || C.atEnd n g x i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [occupied,atEnd,decide_eq_true_eq,
    Bool.or_eq_true]
  constructor
  · rintro ⟨j,hj,hx,hactive⟩
    rcases C.endpoint j hj i hi hactive with hl | hr
    · exact Or.inl ⟨j,hj,⟨hx,hl⟩,hactive⟩
    · exact Or.inr ⟨j,hj,⟨hx,hr⟩,hactive⟩
  · rintro (⟨j,hj,⟨hx,_⟩,hactive⟩ | ⟨j,hj,⟨hx,_⟩,hactive⟩) <;>
      exact ⟨j,hj,hx,hactive⟩

theorem atom {w : K} (hw : 0 ≤ w) (g : Fin m) (x : A) :
    ∑ i ∈ range n, change w (C.occupied g x i) (C.occupied g x (i+1)) ≤ 2*w := by
  have hl (i : ℕ) (_ : i < n) : C.atEnd 0 g x (i+1) → C.atEnd 0 g x i := by
    simp only [atEnd,decide_eq_true_eq]
    rintro ⟨j,hj,⟨hx,h₁⟩,h₂⟩
    exact ⟨j,hj,⟨hx,h₁⟩,h₁.1.trans (C.monotone (Nat.zero_le _)),
      lt_of_le_of_lt (C.monotone (Nat.le_succ i)) h₂.2⟩
  have hr (i : ℕ) (hi : i < n) : C.atEnd n g x i → C.atEnd n g x (i+1) := by
    simp only [atEnd,decide_eq_true_eq]
    rintro ⟨j,hj,⟨hx,h₁⟩,h₂⟩
    exact ⟨j,hj,⟨hx,h₁⟩,h₂.1.trans (C.monotone (Nat.le_succ i)),
      lt_of_le_of_lt (C.monotone hi) h₁.2⟩
  apply le_trans _ (two_changes hw _ _ hl hr)
  apply sum_le_sum
  intro i hi
  rw [C.split g x (Nat.le_of_lt (mem_range.mp hi)), C.split g x (mem_range.mp hi)]

variable [Fintype A]

def variation (w : A → K) (i : ℕ) :=
  ∑ g, ∑ x, change (w x) (C.occupied g x i) (C.occupied g x (i+1))

theorem total {w : A → K} (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1) :
    ∑ i ∈ range n, C.variation w i ≤ (m : K)*2 := by
  unfold variation
  rw [sum_comm]
  have hg (g : Fin m) :
      ∑ i ∈ range n, ∑ x, change (w x) (C.occupied g x i) (C.occupied g x (i+1)) ≤ 2 := by
    rw [sum_comm]
    apply (sum_le_sum (s := univ) (fun x _ => C.atom (hw x) g x)).trans
    rw [← mul_sum]
    linarith
  apply (sum_le_sum (s := univ) (fun g _ => hg g)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem nonneg {w : A → K} (hw : ∀ x, 0 ≤ w x) (i : ℕ) :
    0 ≤ C.variation w i := by
  refine sum_nonneg fun _ _ => sum_nonneg fun x _ => ?_
  unfold change
  split <;> first | exact hw x | exact le_rfl

end Copy

/-- Count a change at the unit of its left slot. Any window containing both
slots of the change includes this unit. -/
def window (v : ℕ → K) (coord : ℕ → ℤ) (n b : ℕ) (u : ℤ) :=
  ∑ i ∈ range n, if u ∈ Icc (coord i - b) (coord i + b) then v i else 0

/-- Each increment occurs in at most 2b+1 windows, independent of how many
increments have the same unit coordinate. -/
theorem sum_windows (v : ℕ → K) (hv : ∀ i, 0 ≤ v i)
    (coord : ℕ → ℤ) (n b : ℕ) (U : Finset ℤ) :
    ∑ u ∈ U, window v coord n b u ≤ ((2*b+1 : ℕ) : K) * ∑ i ∈ range n, v i := by
  unfold window
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hv i)
  apply Nat.cast_le.mpr
  apply (card_le_card (show U.filter (fun u => u ∈ Icc (coord i - b) (coord i + b)) ⊆
      Icc (coord i - b) (coord i + b) from fun _ hu => (mem_filter.mp hu).2)).trans
  rw [Int.card_Icc]
  omega

/-- Count all possible continuation coordinates in one copy. Summing
overlapping neighborhoods directly avoids any end-of-copy exception. -/
theorem Copy.possible [Fintype A] (C : Copy ι A m n) {w : A → K}
    (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1) (coord : ℕ → ℤ)
    {S : ℕ} (hS : 8 ≤ S) (hm : m ≤ S) (U : Finset ℤ)
    (hU : ∀ u ∈ U, 1 / (S : K)^120 ≤ window (C.variation w) coord n (8*S^8) u) :
    U.card ≤ S^132 := by
  have h := (sum_le_sum hU).trans
    ((sum_windows (C.variation w) (C.nonneg hw) coord n _ U).trans
      (mul_le_mul_of_nonneg_left (C.total hw h₁) (by positivity)))
  have hs : 0 < S := by omega
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at h
  have ht : U.card ≤ (2*(8*S^8)+1)*(m*2)*S^120 := by exact_mod_cast h
  have hx : 2*(8*S^8)+1 ≤ 17*S^8 := by
    have := Nat.pow_pos (n := 8) hs
    omega
  have hy : 34 ≤ S^3 := le_trans (by decide : 34 ≤ 8^3) (Nat.pow_le_pow_left hS 3)
  calc
    _ ≤ _ := ht
    _ ≤ 17*S^8*(S*2)*S^120 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hx (Nat.mul_le_mul_right _ hm))
    _ = 34 * S^129 := by ring
    _ ≤ S^3 * S^129 := Nat.mul_le_mul_right _ hy
    _ = S^132 := (pow_add _ _ _).symm

/-- Union bound over all copies met at a transition. -/
theorem count_copies {L : Type*} [DecidableEq L] (copies : Finset L)
    (units : L → Finset ℤ) {S : ℕ} (hS : 8 ≤ S)
    (hc : copies.card ≤ 2*(1+2*S))
    (hu : ∀ i ∈ copies, (units i).card ≤ S^132) :
    (∑ i ∈ copies, (units i).card) ≤ S^180 := by
  have hs : 0 < S := by omega
  apply (sum_le_sum hu).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  have hc' : copies.card ≤ S^2 := by nlinarith
  apply (Nat.mul_le_mul_right _ hc').trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right hs (by decide)

end DSA.Reserve.Variation
