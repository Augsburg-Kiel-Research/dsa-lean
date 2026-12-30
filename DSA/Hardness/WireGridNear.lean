/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFixedNear
public import DSA.Hardness.WireGridQueryTime

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


open GridProgram

variable {f : CNF ℕ → CNF ℕ} {L p q : ℕ} {b : ℚ}

theorem Near.small_grid (near : Near f q) (h : GapMap f L p b) :
    ImageBound (SeparatesOn smallPalette) (fun x => x.2.1) 1 q := by
  let n := copies b
  let a := 42336*n
  obtain ⟨E,he⟩ := near.count
  refine ⟨_,(poly_smallQuery n (factorD b)).comp h.time,fun _ sep =>
    ⟨fun φ => (smallQuery_correct h sep φ).1,a*E+1,Nat.succ_pos _,?_⟩⟩
  intro φ
  rw [pow_one]
  refine (smallQuery_correct h sep φ).2.trans ?_
  calc
    _ ≤ a*(E*inputSize φ*(Nat.clog 2 (inputSize φ))^q) := Nat.mul_le_mul_left _ (he φ)
    _ = a*E*inputSize φ*(Nat.clog 2 (inputSize φ))^q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem Near.large_grid (near : Near f q) (h : GapMap f L p b) :
    ImageBound (SeparatesOn largePalette) (fun x => x.2.1) 1 (q+1) := by
  let n := copies b
  let a := 423360*n
  obtain ⟨E,he⟩ := near.count
  let B := Nat.clog 2 (126*n*E)+1+q
  refine ⟨_,(poly_largeQuery n (factorD b)).comp h.time,fun _ sep =>
    ⟨fun φ => (largeQuery_correct h sep φ).1,a*E*B+1,Nat.succ_pos _,?_⟩⟩
  intro φ
  have pos := Nat.mul_pos (copies_pos b) (count_bounds (f φ)).1
  let d := Nat.clog 2 (inputSize φ)
  have length : GridPadding.bits (n*ClauseInput.count (f φ)) ≤ B*d := by
    refine clog_of_near (le_max_left _ _) ((GridPadding.row_bounds pos).2.trans ?_)
    exact (Nat.mul_le_mul_left 126 (Nat.mul_le_mul_left n (he φ))).trans_eq (by ring)
  rw [pow_one]
  refine (largeQuery_correct h sep φ).2.trans ?_
  calc
    _ ≤ a*(E*inputSize φ*d^q)*(B*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (he φ)) length
    _ = a*E*B*inputSize φ*d^(q+1) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end DSA.Hardness.Wire
