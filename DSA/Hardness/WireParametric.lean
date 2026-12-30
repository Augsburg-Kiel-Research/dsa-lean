/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireConclusions

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

open Filter Asymptotics
open TimeTransfer (shRate doubleRate parameter)

/-!
## A common clock for variants of the storage problem

Only the correctness of the query, its polynomial construction cost
and the accuracy denominator are needed. The separation promise can describe
any additional restrictions placed on the answers or the list.
-/

namespace Parametric

variable {X : Type} (enc : X ↪ List Bool) (d : X → ℕ) (D : Set X → Prop)

def TestsFor {α : Type} (out : α ↪ List Bool) (f : X → α) : Prop :=
  ∃ test : X × α → Bool, ComputableInPolyTime test (encProd enc out) encBool ∧
    D {x | test (x,f x) = true}

def scale (C : ℕ) (x : X) : ℕ := 2^(d x / C)

abbrev Budget (rate : ℕ → ℝ) :=
  ∃ (α : Type) (out : α ↪ List Bool) (solve : X → α),
    TestsFor enc D out solve ∧ Bit.Exp solve enc out (rate ∘ d)

structure Conclusions (C : ℕ) : Prop where
  positive : 0 < C
  hard : ∀ {A : Set X}, D A → NPHard enc A
  power : SH → ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {A : Set X}, D A →
    ¬ DecidableInPowerExpTime A enc (scale d C) δ
  approximation : SH → ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {u : ℕ → ℝ},
    u =O[atTop] shRate C δ → ¬ Budget enc d D u
  weak : TimeTransfer.Weak (Bit.Decides SAT encCNF Bit.nativeSize) → ∀ {w u : ℕ → ℝ},
    w =o[atTop] (fun n : ℕ => (n : ℝ)) → u =O[atTop] doubleRate w → ¬ Budget enc d D u
  quasi : NoQP → ∀ {a : ℝ}, 0 ≤ a → ∀ {u : ℕ → ℝ},
    u =O[atTop] TimeTransfer.power a → ¬ Budget enc d D u
  logarithmic : ∀ {a : ℝ}, 0 ≤ a → TimeTransfer.LogHard (Bit.Decides SAT encCNF Bit.nativeSize) a →
    ∀ {u : ℕ → ℝ}, u =o[atTop] parameter C a → ¬ Budget enc d D u

variable {enc d D} {C : ℕ} {r : CNF ℕ → X}

theorem conclusions (hc : 0 < C) (hr : ComputableInPolyTime r encCNF enc)
    (denom : ∀ φ, d (r φ) = C * Nat.clog 2 (inputSize φ))
    (ok : ∀ {A}, D A → ∀ φ, φ ∈ SAT ↔ r φ ∈ A) :
    Conclusions enc d D C := by
  have correct {α : Type} {test : X × α → Bool} {solve : X → α}
      (sep : D {x | test (x,solve x) = true}) :
      ∀ φ, φ ∈ SAT ↔ test (r φ,solve (r φ)) = true :=
    fun φ => ok sep φ
  refine ⟨hc,?_,?_,?_,?_,?_,?_⟩
  · intro A sep
    exact CookLevin.SAT_npHard.trans ⟨_,hr,fun φ => ok sep φ⟩
  · intro sh δ hδ hu A sep
    refine sh.not_decidableInPowerExpTime_of_linear_reduction (K := 4) hδ hu hr
      (fun φ _ => ok sep φ) ?_
    intro φ width
    have le : scale d C (r φ) < 2 * inputSize φ := by
      unfold scale
      rw [denom]
      exact (exponent_bounds (show 2 ≤ inputSize φ from le_max_left _ _) hc).2.2.2
    rw [inputSize_width width] at le
    omega
  · rintro sh δ hl hu u rate ⟨_,_,_,⟨test,ht,sep⟩,time⟩
    obtain ⟨T,dec,small⟩ := Bit.denom_sh (μ := inputSize)
      hr time ht (correct sep) denom hc hu.le rate
    exact Bit.native_sh sh δ hl hu T dec small
  · rintro hyp w u hw rate ⟨_,_,_,⟨test,ht,sep⟩,time⟩
    obtain ⟨κ,hκ,_,hard⟩ := Bit.native_weak hyp
    obtain ⟨T,dec,small⟩ := Bit.denom_weak (μ := inputSize)
      hr time ht (correct sep) denom hc hκ hw rate
    exact hard T dec small
  · rintro nq a ha u rate ⟨_,_,_,⟨test,ht,sep⟩,time⟩
    have sat := Bit.qp_denom (C := C)
      hr time ht (correct sep) denom poly_inputSize ha rate
    obtain ⟨β,e,A,np,hard⟩ := nq
    obtain ⟨r,hr,mem⟩ := CookLevin.SAT_npHard e A np
    exact hard (Bit.qp_reduction hr mem sat)
  · rintro a ha hyp u rate ⟨_,_,_,⟨test,ht,sep⟩,time⟩
    obtain ⟨T,dec,small⟩ := Bit.denom_little (μ := inputSize)
      hr time ht (correct sep) denom hc ha rate
    exact Bit.native_log ha hyp T dec small

end Parametric
end DSA.Hardness.Wire
