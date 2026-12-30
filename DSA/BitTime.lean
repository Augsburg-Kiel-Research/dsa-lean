/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Main

@[expose] public section

/-!
# The running time in the form stated in the paper

On a valid instance d is positive and the inner exponent is a constant
times d times the binary length of d. The maximum in the definition
also gives a time bound for tapes with a nonpositive decoded accuracy.
-/

namespace DSA.Machine
open Turing.MultiTapeTM

def bitBudget (a c b d n : ℕ) :=
  b * (2 ^ (2 ^ (a * max 1 d * (d.log2+1))) * (n+1)^c)

theorem power_bound (a d : ℕ) :
    single a d ≤ 2 ^ (4 * a * max 1 d * (d.log2+1)) := by
  have hb : 2*(d+1) ≤ 2^(d.log2+2) := by
    rw [pow_succ 2 (d.log2+1),mul_comm]
    exact Nat.mul_le_mul_right _ (show d+1 ≤ 2^(d.log2+1) from Nat.lt_log2_self)
  apply (Nat.pow_le_pow_left hb (a*(d+1))).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul (show d.log2+2 ≤ 2*(d.log2+1) by omega)
    (Nat.mul_le_mul_left a (show d+1 ≤ 2*max 1 d by omega))).trans ?_
  exact le_of_eq (by ring)

theorem budget_bound (a c b d n : ℕ) : budget a c b d n ≤ bitBudget (4*a) c b d n :=
  Nat.mul_le_mul_left b (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (power_bound a d)))

noncomputable def bitBound (a c b : ℕ) (w : Tape) := bitBudget a c b (parameter w) w.length

theorem bitBound_input (a c b : ℕ) {n : ℕ} (X : Instance (Fin n)) {ε : ℚ} (he : 0 < ε) :
    let d := ⌈1 / ε⌉₊
    let N := (input ε X).length
    bitBound a c b (input ε X) = b * (2 ^ (2 ^ (a * d * (d.log2+1))) * (N+1)^c) := by
  have hp : 1 ≤ Rounding.accuracy ε := Nat.ceil_pos.mpr (one_div_pos.mpr he)
  rw [bitBound,bitBudget,parameter_input,max_eq_right hp]
  rfl

/-- A single machine, with absolute constants independent of both the
number of requests and the requested accuracy. -/
theorem bit_time :
    ∃ a c b : ℕ, ComputableTidilyInTimeAndSpace DSA.allocate encBits encBits
      (bitBound a c b) (bitBound a c b) := by
  obtain ⟨a,c,b,hm⟩ := allocate_time
  exact ⟨4*a,c,b,hm.mono (fun _ => budget_bound _ _ _ _ _) (fun _ => budget_bound _ _ _ _ _)⟩

end DSA.Machine

namespace DSA
open Machine Turing.MultiTapeTM

/-- A single deterministic machine, from its initial configuration on the
original input to its halting configuration with the requested placement.
The tape count, state space and time constants are fixed before the input. -/
theorem unrestricted_run :
    ∃ (a c b k : ℕ) (Q : Type) (_ : Finite Q) (tm : Turing.MultiTapeTM k Bool Q),
    ∀ {n : ℕ} (X : Instance (Fin n)) (ε : ℚ), 0 < ε → ε ≤ 1 →
    ∃ (y : Fin n → ℚ) (C : ℚ) (p : tm.RunPath (input ε X)),
      p.head = Turing.wordsCfg (input ε X) (some tm.q₀) (fun _ => []) [] ∧
      p.last = Turing.wordsCfg (input ε X) none (fun _ => []) (output y) ∧
      (let d := ⌈1 / ε⌉₊
       p.time ≤ b * (2 ^ (2 ^ (a * d * (d.log2+1))) * ((input ε X).length+1)^c)) ∧
      X.Fits (fun i => (y i : ℝ)) C ∧
      (∀ (v : Fin n → ℝ) (H : ℝ), X.Fits v H → (C : ℝ) ≤ (1+ε)*H) ∧
      ((∃ h, X.Integral h) → ∀ i, ∃ b : ℕ, y i = b) := by
  obtain ⟨a,c,b,k,Q,hQ,tm,hm⟩ := bit_time
  refine ⟨a,c,b,k,Q,hQ,tm,?_⟩
  intro n X ε hε h1
  obtain ⟨y,C,he,hfit,hopt,hint⟩ := allocate_spec X ε hε h1
  obtain ⟨p,hp,ho,ht,_⟩ := computesTidily_iff.mp (hm (input ε X))
  rw [bitBound_input a c b X hε] at ht
  change p.last = Turing.wordsCfg _ none _ (allocate (input ε X)) at ho
  rw [he] at ho
  exact ⟨y,C,p,hp,ho,ht,hfit,hopt,hint⟩

end DSA
