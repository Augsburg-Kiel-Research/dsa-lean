/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireNear
public import DSA.Hardness.WireFixedQueryTime

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

open Fixed

variable {f : CNF ℕ → CNF ℕ} {L p q : ℕ} {b : ℚ}

theorem Near.three (near : Near f q) (h : GapMap f L p b) :
    ImageBound (SeparatesOn (fun H => H = {5,6,32})) Prod.fst 2 q := by
  let n := threeCopies b
  let C := threeFactor b
  obtain ⟨E,he⟩ := near.count
  refine ⟨_,(poly_threeQuery n C).comp h.time,fun _ sep =>
    ⟨fun φ => (threeQuery_correct h sep φ).1, C^2*16*n*E+1,Nat.succ_pos _,?_⟩⟩
  intro φ
  refine (threeQuery_correct h sep φ).2.trans ?_
  calc
    _ ≤ C^2*16*n*(E*inputSize φ*(Nat.clog 2 (inputSize φ))^q) :=
      Nat.mul_le_mul_left _ (he φ)
    _ = C^2*16*n*E*inputSize φ*(Nat.clog 2 (inputSize φ))^q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem clog_of_near {a S m : ℕ} (hS : 2 ≤ S)
    (bound : m ≤ a*S*(Nat.clog 2 S)^q) :
    Nat.clog 2 m ≤ (Nat.clog 2 a+1+q)*Nat.clog 2 S := by
  let d := Nat.clog 2 S
  have hd : 0 < d := Nat.clog_pos (by decide) hS
  have A : a ≤ 2^(Nat.clog 2 a*d) :=
    (Nat.le_pow_clog (by decide : 1 < 2) a).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hd))
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ _ := bound
    _ ≤ 2^(Nat.clog 2 a*d)*2^d*(2^d)^q := Nat.mul_le_mul
      (Nat.mul_le_mul A (Nat.le_pow_clog (by decide) S)) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      unfold d
      ring

theorem Near.six (near : Near f q) (h : GapMap f L p b) :
    ImageBound (SeparatesOn (fun H => H = {5,6,7,12,24,48})) Prod.fst 2 (q+2) := by
  let n := sixCopies b
  let C := sixFactor b
  obtain ⟨E,he⟩ := near.count
  let B := Nat.clog 2 (32*n*E)+1+q
  let a := C^2*16*n
  refine ⟨_,(poly_sixQuery n C).comp h.time,fun _ sep =>
    ⟨fun φ => (sixQuery_correct h sep φ).1,a*E*B^2+1,Nat.succ_pos _,?_⟩⟩
  intro φ
  have pos : 0 < n*ClauseInput.count (f φ) := Nat.mul_pos
    (ThreePadding.sixRepeat_pos (adjusted b) incidence) (count_bounds _).1
  let d := Nat.clog 2 (inputSize φ)
  have length : ThreePadding.bits (n*ClauseInput.count (f φ)) ≤ B*d := by
    refine clog_of_near (le_max_left _ _) ((ThreePadding.row_bounds pos).2.trans ?_)
    exact (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left n (he φ))).trans_eq (by ring)
  refine (sixQuery_correct h sep φ).2.trans ?_
  calc
    _ ≤ a*(E*inputSize φ*d^q)*(B*d)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (he φ)) (Nat.pow_le_pow_left length _)
    _ = a*E*B^2*inputSize φ*d^(q+2) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end DSA.Hardness.Wire
