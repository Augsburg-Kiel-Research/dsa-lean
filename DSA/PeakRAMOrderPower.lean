/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderWrite

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! Parameter generation on the binary RAM. Repeated multiplication
is used only for fixed powers appearing in the reduction formulas. -/

variable {B r x : ℕ} {m : Mem} {I : Words}

def multiply (i r c k : ℕ) :=
  set (.lit i) (.lit c) ▷ scan 70 (.lit k) (set (.lit i) (reg i * reg r))

def multCost (k : ℕ) := 1+(1+(k*(1+1+1)+1))

theorem multiply_run (I : Words) (i c k : ℕ) (h : m r = x)
    (hx : 0 < x) (hb : c*x^k ≤ B) (hk : k ≤ B)
    (hi : i ≠ 70 := by decide) (hr : r ≠ 70 := by decide) (hir : r ≠ i := by decide)
    (fa : Fit (.lit i) := by decide) (fb : Fit (.lit c) := by decide)
    (fc : Fit (.lit k) := by decide) (fd : Fit (reg i * reg r) := by decide) :
    ∃ t, Runs B I (multiply i r c k) m t (multCost k) ∧ t i = c*x^k ∧
      ∀ j, j ≠ i → j ≠ 70 → t j = m j := by
  let R (p : ℕ) (t : Mem) := t 70 = p ∧ t i = c*x^p ∧ ∀ j, j ≠ i → j ≠ 70 → t j = m j
  have init : R 0 (write (write m i c) 70 0) :=
    ⟨write_eq ..,by rw [write_ne hi,write_eq,pow_zero,mul_one],
      fun j hji hj => by rw [write_ne hj,write_ne hji]⟩
  have step (p : ℕ) (hp : p < k) (t : Mem) (ht : R p t) :
      ∃ u, Runs B I (set (.lit i) (reg i * reg r)) t u 1 ∧ u 70 = p ∧
        R (p+1) (write u 70 (p+1)) := by
    obtain ⟨he,hc,hu⟩ := ht
    have hg := ((register (B := B) (I := I) hc).mul (register ((hu r hir hr).trans h))).eq
      (show c*x^p*x = c*x^(p+1) by rw [pow_succ,mul_assoc])
    refine ⟨_,hg.assign i ((Nat.mul_le_mul_left c (Nat.pow_le_pow_right hx hp)).trans hb) fd fa,
      (write_ne (Ne.symm hi) _ _).trans he,write_eq ..,?_,?_⟩
    · rw [write_ne hi,write_eq]
    intro j hji hj
    rw [write_ne hj,write_ne hji,hu j hji hj]
  obtain ⟨t,ht,_,he,hf⟩ := scanning (b := .lit k) R (fun _ _ _ a => ⟨a.1,lit _⟩)
    hk step init (by decide) (by decide) fc
  have hc : c ≤ B := (Nat.le_mul_of_pos_right _ (Nat.pow_pos hx)).trans hb
  exact ⟨t,((lit c).assign i hc fb fa).seq ht,he,hf⟩

open DSA.Parameters

variable {D : ℕ}

set_option exponentiation.threshold 512 in
theorem scale_bound (hd : 1024 ≤ D) (hb : 2^(D^6) ≤ B) :
    let S := base D
    let T := tinyDen D S
    T ≤ B ∧ Parameters.precision D S ≤ B ∧
    destinations D S ≤ B ∧ count S (D+1) ≤ B ∧
    2*S^49 ≤ B ∧ 2*S^406 ≤ B ∧ S ≤ B ∧ D+3 ≤ B ∧ classes D ≤ B := by
  let S := base D
  have hs : 0 < S := by have := base_large hd;unfold S;omega
  have hp := D_pos hd
  have hu : Parameters.bits D ≤ classes D := Nat.le_mul_of_pos_left _ hp
  have hv : D^5 ≤ D^6 := Nat.pow_le_pow_right hp (by decide)
  have hc := classes_le hd
  have ht : tinyDen D S ≤ B := (tiny_le hd).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : Parameters.bits D ≤ D^6)).trans hb)
  have hz : Parameters.precision D S ≤ B := (Nat.le_self_pow (by decide : 40 ≠ 0) _).trans ht
  have he : count S (D+1) ≤ B :=
    ((Nat.le_mul_of_pos_left _ (show 0 < 10^5*S^2 by positivity)).trans
      (Nat.le_mul_of_pos_right _ (destinations_pos D S))).trans hz
  have hv' : 2*S^406 ≤ B := by
    have hh : 2*S^406 = rows S * (2*S^6) := by
      rw [rows,show 406 = 400+6 by rfl,pow_add];ring
    rw [hh]
    exact (Nat.le_mul_of_pos_right _ (show 0 < (2*S^49)^(D+1) by positivity)).trans he
  have hv'' : S ≤ B := (Nat.le_self_pow (by decide : 406 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hv')
  refine ⟨ht,hz,?_,he,(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by decide : 49 ≤ 406))).trans hv',
    hv',hv'',(base_large hd).trans hv'',?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (count_pos hs (D+1)))).trans hz
  have := Nat.lt_two_pow_self (n := D^6)
  omega

end DSA.RAM.Peak.Order
