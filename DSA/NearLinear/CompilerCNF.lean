/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.CNF
import all CslibFrontier.Computability.Circuit.Frontier.Compiler.CNF
import CslibFrontier.Computability.Circuit.Program

/-! # Clause size and extension of assignments in the frontier circuit compiler -/

public section

namespace Cslib.Circuits.Frontier.Compiler

open Cslib.Logic.PL Set

variable {σ : Signature} {n m : ℕ}

/-- Bounded fan-in gives at most a constant number of clauses per gate and output. -/
theorem length_toCNF_le_size {c : Circuit σ n m} (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) {k : ℕ} (hfan : c.FanInAtMost k) :
    (toCNF c I acc).length ≤ 2 ^ (k + 1) * (c.size + m) := by
  change ((toCSP c).toCNF (circuitSem I acc)).length ≤ _
  refine (CSP.length_toCNF_le _ fun _ hcon => length_scope_le_of_mem_toCSP hfan hcon).trans ?_
  rw [toCSP, length_toCSPCode]
  unfold reachGateCountCode
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact List.countP_le_length.trans_eq (by simp)

/-- A Boolean assignment satisfying the compiled clauses gives an accepted circuit input on
the initial segment of variables. -/
theorem accepts_of_eval_toCNF (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) (τ : ℕ → Bool) (h : (toCNF c I acc).eval τ = true) :
    ∀ o, acc o (c.eval I (fun i => τ i.val) o) = true :=
  (satisfies_iff.mp ((eval_toCNF_iff_satisfies_network c I acc τ).mp h)).1

/-- Every accepted input extends to a satisfying assignment of the compiled clauses,
using that input on the initial segment of variables. -/
theorem exists_eval_toCNF_of_accepts (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) (x : Fin n → Bool)
    (h : ∀ o, acc o (c.eval I x o) = true) :
    ∃ τ : ℕ → Bool, (∀ i : Fin n, τ i.val = x i) ∧ (toCNF c I acc).eval τ = true := by
  let τ := fun v => if hv : v < n + c.size then c.program.trace I x (Wire.ofNat v hv) else false
  have hw (w : Wire n c.size) : τ w.toNat = c.program.trace I x w := by
    simp [τ, w.toNat_lt]
  have hin (i : Fin n) : τ i.val = x i := hw (.input i)
  refine ⟨τ, hin, (eval_toCNF_iff_satisfies_network c I acc τ).mpr ?_⟩
  rw [show (fun i : Fin n => τ i.val) = x from funext hin]
  exact satisfies_iff.mpr ⟨h, funext fun e => hw e.signal.val⟩

end Cslib.Circuits.Frontier.Compiler
