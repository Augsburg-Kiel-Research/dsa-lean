/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFacts
public import DSA.Hardness.WireReduction
public import DSA.Hardness.WireRestricted
public import DSA.Hardness.BitGeneralRates
public import DSA.Hardness.TimeTransferExclusions

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

open Filter Asymptotics
open TimeTransfer (denom lg power scaled doubleRate parameter shRate)

/-!
## Running-time lower bounds for one binary machine

A test may read both the query and the answer. It is polynomial in
their combined length. Its input includes the known peak, avoiding
any need to recompute the peak on an arbitrary query.
-/

theorem tests_basic_value {v : Query → Ratio}
    (good : ∀ x : Query, ∀ hx : Valid x, 0 < (v x).2 ∧
      ValueEstimate (read x.2.2 hx.proper) (1+1/(x.1 : ℝ)) (value (v x))) :
    TestsFor Separates encRatio v :=
  ⟨_,poly_valueTest,separates_of_value good⟩

theorem tests_basic_placement {y : Query → List Ratio}
    (good : ∀ x : Query, ∀ hx : Valid x, (∀ v ∈ y x, 0 < v.2) ∧
      ∃ H, (read x.2.2 hx.proper).Approx (1+1/(x.1 : ℝ)) (placement x.2.2 (y x)) H) :
    TestsFor Separates encPlacement y :=
  ⟨_,poly_placementTest,separates_of_placement good⟩

abbrev sourceTime := Bit.Decides SAT encCNF inputSize

abbrev Budget (rate : ℕ → ℝ) :=
  ∃ (α : Type) (out : α ↪ List Bool) (solve : Query → α),
    TestsFor Separates out solve ∧ Bit.Exp solve encQuery out (rate ∘ Prod.fst)

variable {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b)
    {u w : ℕ → ℝ} {a δ : ℝ}

theorem Budget.transfer {u : ℕ → ℝ} (t : Budget u) (h : GapMap f L p b)
    {R : Prop}
    (step : ∀ {α : Type} {out : α ↪ List Bool} {solve : Query → α}
        {test : Query × α → Bool},
      Bit.Exp solve encQuery out (u ∘ Prod.fst) →
      ComputableInPolyTime test (encProd encQuery out) encBool →
      (∀ φ, φ ∈ SAT ↔ test (reduce f (multiplier L p b) φ,
        solve (reduce f (multiplier L p b) φ)) = true) → R) : R := by
  obtain ⟨_,_,_,⟨test,ht,sep⟩,time⟩ := t
  exact step time ht fun φ => (reduction h sep φ).2.1

include h

theorem exclude_log (hyp : TimeTransfer.LogHard sourceTime a) (ha : 0 ≤ a)
    (hu : u =o[atTop] parameter (multiplier L p b) a) : ¬ Budget u := by
  intro t
  apply t.transfer h
  intro α out solve test time ht he
  have hc := Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1
  obtain ⟨T,dec,small⟩ := Bit.denom_little (μ := inputSize)
    (poly_reduce _ h.time) time ht he (fun _ => rfl) hc ha hu
  exact hyp T dec small

theorem exclude_superlog (hyp : TimeTransfer.LogHard sourceTime a) (ha : 0 ≤ a)
    (hw : ∀ c : ℝ, ∀ᶠ d : ℕ in atTop, c*lg d ≤ w d)
    (hu : u =O[atTop] doubleRate (fun d => (d : ℝ)/(multiplier L p b) - w d)) :
    ¬ Budget u :=
  exclude_log h hyp ha (hu.trans_isLittleO (TimeTransfer.superlog _ a hw))

theorem exclude_sh (hyp : TimeTransfer.SH sourceTime) (hl : 0 < δ) (hd : δ < 1)
    (hu : u =O[atTop] shRate (multiplier L p b) δ) : ¬ Budget u := by
  intro t
  apply t.transfer h
  intro α out solve test time ht he
  have hc := Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1
  obtain ⟨T,dec,small⟩ := Bit.denom_sh (μ := inputSize)
    (poly_reduce _ h.time) time ht he (fun _ => rfl) hc hd.le hu
  exact hyp δ hl hd T dec small

theorem exclude_weak (hyp : TimeTransfer.Weak sourceTime)
    (hw : w =o[atTop] (fun n : ℕ => (n : ℝ))) (hu : u =O[atTop] doubleRate w) :
    ¬ Budget u := by
  intro t
  apply t.transfer h
  intro α out solve test time ht he
  obtain ⟨κ,hκ,_,hard⟩ := hyp
  have hc := Nat.zero_lt_of_lt (multiplier_spec L p h.positive).1
  obtain ⟨T,dec,small⟩ := Bit.denom_weak (μ := inputSize)
    (poly_reduce _ h.time) time ht he (fun _ => rfl) hc hκ hw hu
  exact hard T dec small

end DSA.Hardness.Wire
