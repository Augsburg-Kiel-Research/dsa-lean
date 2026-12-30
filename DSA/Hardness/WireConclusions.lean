/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireSH
public import DSA.Hardness.WireArityPower
public import DSA.Hardness.BitGeneralSource
public import DSA.Hardness.BitGeneralQP

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

open Filter Asymptotics
open TimeTransfer (power parameter shRate doubleRate)

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
include h in
theorem exclude_qp (hyp : NoQP) {u : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : u =O[atTop] TimeTransfer.power a) : ¬ Budget u := by
  intro t
  apply t.transfer h
  intro α out solve test time ht he
  have sat := Bit.qp_denom (C := multiplier L p b)
    (poly_reduce _ h.time) time ht he (fun _ => rfl) poly_inputSize ha hu
  obtain ⟨β,e,A,np,hard⟩ := hyp
  obtain ⟨r,hr,mem⟩ := CookLevin.SAT_npHard e A np
  exact hard (Bit.qp_reduction hr mem sat)

abbrev nativeTime := Bit.Decides SAT encCNF Bit.nativeSize

structure Conclusions (C : ℕ) : Prop extends LowerBound C where
  approximation : SH → ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {u : ℕ → ℝ},
    u =O[atTop] shRate C δ → ¬ Budget u
  weak : TimeTransfer.Weak nativeTime → ∀ {w u : ℕ → ℝ},
    w =o[atTop] (fun n : ℕ => (n : ℝ)) → u =O[atTop] doubleRate w → ¬ Budget u
  quasi : NoQP → ∀ {a : ℝ}, 0 ≤ a → ∀ {u : ℕ → ℝ}, u =O[atTop] TimeTransfer.power a → ¬ Budget u
  logarithmic : ∀ {a : ℝ}, 0 ≤ a → TimeTransfer.LogHard nativeTime a →
    ∀ {u : ℕ → ℝ}, u =o[atTop] parameter C a → ¬ Budget u
  heights : SH → ∀ g : ℕ → ℝ, (∀ k, 0 ≤ g k) →
    g =o[atTop] (fun k : ℕ => (k : ℝ)) →
      ∃ k : ℕ, ∀ u, u =O[atTop] TimeTransfer.power (g k) → ¬ RestrictedBudget (fun H => H.card ≤ k) u

include h in
theorem conclusions : Conclusions (multiplier L p b) where
  toLowerBound := lower_bound h
  approximation := by
    intro sh δ hl hu u time
    exact exclude_sh h (Bit.native_sh sh) hl hu time
  weak := by
    intro hyp w u small time
    exact exclude_weak h (Bit.native_weak hyp) small time
  quasi := by
    intro hyp a ha u time
    exact exclude_qp h hyp ha time
  logarithmic := by
    intro a ha hyp u time
    exact exclude_log h (Bit.native_log ha hyp) ha time
  heights hyp := Odd.sublinear h (Bit.native_sh hyp)

end DSA.Hardness.Wire
