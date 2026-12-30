/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireArity
public import DSA.Hardness.WireRates
public import DSA.Hardness.BitGeneralPower

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

open Filter Asymptotics
open TimeTransfer (power)

/-- Time allowed for a solver on a family with a prescribed set
or number of distinct heights. -/
def RestrictedBudget (D : Finset ℕ → Prop) (u : ℕ → ℝ) :=
  ∃ (α : Type) (out : α ↪ List Bool) (solve : Query → α),
    TestsFor (SeparatesOn D) out solve ∧ Bit.Exp solve encQuery out (u ∘ Prod.fst)

namespace Odd

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h

theorem exclude (hyp : TimeTransfer.SH sourceTime) (t : ℕ) {u : ℕ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (lt : a*p < (t : ℝ)+2) (hu : u =O[atTop] power a) :
    ¬ RestrictedBudget (few t) u := by
  rintro ⟨α,out,solve,⟨test,ht,sep⟩,time⟩
  let r := query t (copies t b) (factorD t b) ∘ f
  have hr := (poly_query t (copies t b) (factorD t b)).comp h.time
  have he : ∀ φ, φ ∈ SAT ↔ test (r φ,solve (r φ)) = true :=
    fun φ => (correct h t sep φ).1
  obtain ⟨K,hK,size'⟩ := size h t sep
  exact Bit.power_output hr time ht he size' hK ha (by push_cast; exact lt) hu hyp

/-- Even separate algorithms with separate polynomial degrees for
each height cap cannot attain a sublinear power in that cap. -/
theorem sublinear (hyp : TimeTransfer.SH sourceTime) (g : ℕ → ℝ)
    (nn : ∀ k, 0 ≤ g k) (hg : g =o[atTop] (fun k : ℕ => (k : ℝ))) :
    ∃ k : ℕ, ∀ u, u =O[atTop] power (g k) → ¬ RestrictedBudget (fun H => H.card ≤ k) u := by
  obtain ⟨t,lt⟩ := Bit.sublinear_arity g hg (show 0 < p+1 by omega)
  refine ⟨11*t+6,fun u hu => exclude h hyp t (nn _) ?_ hu⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ p)) (nn _)) lt

end Odd
end DSA.Hardness.Wire
