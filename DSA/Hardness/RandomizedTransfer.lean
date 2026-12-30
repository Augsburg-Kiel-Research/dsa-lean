/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RandomizedSAT
public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import DSA.Hardness.WireSource

@[expose] public section

/-!
# One-call transfer for randomized approximation schemes

Success means an admissible answer to an individual query. Every
selection of admissible answers must pass the deterministic promise
reduction. This use of selections is only for the proof of correctness.
The deciding machine uses the given solver once and applies the
deterministic test even to unsuccessful answers.
-/

namespace DSA.Hardness.Randomized

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Triples ClauseInput Filter Asymptotics
open TimeTransfer (parameter shRate doubleRate)

def NoQP : Prop :=
  ∃ (α : Type) (e : α ↪ List Bool) (A : Set α), A ∈ NP e ∧ ¬ QP e A

variable {X : Type} (enc : X ↪ List Bool) (d : X → ℕ) (D : Set X → Prop)

def Budget (u : ℕ → ℝ) : Prop :=
  ∃ (α : Type) (out : α ↪ List Bool) (solve : X → ProbComp α) (test : X × α → Bool)
    (good : X → α → Prop), Exp solve enc out (u ∘ d) ∧
    ComputableInPolyTime test (encProd enc out) encBool ∧
    (∀ x, Success (solve x) (good x)) ∧
    ∀ f : X → α, (∀ x, good x (f x)) → D {x | test (x,f x) = true}

structure Conclusions (C : ℕ) : Prop where
  positive : 0 < C
  approximation : TimeTransfer.SH satTime → ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {u : ℕ → ℝ},
    u =O[atTop] shRate C δ → ¬ Budget enc d D u
  weak : TimeTransfer.Weak satTime → ∀ {w u : ℕ → ℝ},
    w =o[atTop] (fun n : ℕ => (n : ℝ)) → u =O[atTop] doubleRate w → ¬ Budget enc d D u
  quasi : NoQP → ∀ {a : ℝ}, 0 ≤ a → ∀ {u : ℕ → ℝ},
    u =O[atTop] TimeTransfer.power a → ¬ Budget enc d D u
  logarithmic : ∀ {a : ℝ}, 0 ≤ a → TimeTransfer.LogHard satTime a →
    ∀ {u : ℕ → ℝ}, u =o[atTop] parameter C a → ¬ Budget enc d D u

variable {enc d D} {C : ℕ} {r : CNF ℕ → X}

/-- Pointwise success suffices. There is no assumption of a single
random tape that solves every query correctly. -/
theorem Budget.call {u : ℕ → ℝ} (h : Budget enc d D u)
    {Y : Type} {B : Set Y} {s : Y → X} (ok : ∀ {A}, D A → ∀ x, x ∈ B ↔ s x ∈ A) :
    ∃ (α : Type) (out : α ↪ List Bool) (solve : X → ProbComp α) (test : X × α → Bool),
      Exp solve enc out (u ∘ d) ∧ ComputableInPolyTime test (encProd enc out) encBool ∧
      ∀ x, Success (solve (s x)) (fun y => (x ∈ B ↔ test (s x,y) = true)) := by
  classical
  obtain ⟨α,out,solve,test,good,time,ht,su,sep⟩ := h
  choose f hf using fun x => (su x).nonempty
  refine ⟨α,out,solve,test,time,ht,fun x => (su _).mono ?_⟩
  intro y hy
  let g (z : X) := if z = s x then y else f z
  have hg (z : X) : good z (g z) := by
    unfold g
    split
    · subst z; exact hy
    · exact hf z
  have hx : x ∈ B ↔ test (s x,g (s x)) = true := ok (sep g hg) x
  simpa only [g,ite_true] using hx

theorem conclusions (hc : 0 < C) (hr : ComputableInPolyTime r encCNF enc)
    (denom : ∀ φ, d (r φ) = C * Nat.clog 2 (inputSize φ))
    (ok : ∀ {A}, D A → ∀ φ, φ ∈ SAT ↔ r φ ∈ A) :
    Conclusions enc d D C := by
  have prep := hr.comp poly_satInput
  have dx (φ : CNF ℕ) : d ((r ∘ satInput) φ) = TimeTransfer.denom C (size φ) := by
    rw [Function.comp_apply,denom,satInput_size]; rfl
  have correct {A} (sep : D A) (φ : CNF ℕ) :
      φ ∈ KSAT 3 ↔ (r ∘ satInput) φ ∈ A :=
    (satInput_iff φ).trans (ok sep _)
  refine ⟨hc,?_,?_,?_,?_⟩
  · intro sh δ hl hu u rate h
    obtain ⟨_,_,_,_,time,ht,he⟩ := h.call correct
    obtain ⟨T,dec,small⟩ := denom_sh prep time ht he dx hc hu.le rate
    obtain ⟨U,decU,smallU⟩ := unpad_big dec small
    exact sh δ hl hu U decU smallU
  · intro hyp w u hw rate h
    obtain ⟨_,_,_,_,time,ht,he⟩ := h.call correct
    obtain ⟨κ,hκ,_,hard⟩ := hyp
    obtain ⟨T,dec,small⟩ := denom_weak prep time ht he dx hc hκ hw rate
    obtain ⟨U,decU,smallU⟩ := unpad_big dec small
    exact hard U decU smallU
  · intro nq a ha u rate h
    obtain ⟨β,e,A,np,hard⟩ := nq
    obtain ⟨g,hg,mem⟩ := CookLevin.SAT_npHard e A np
    have correct' {B} (sep : D B) (x : β) : x ∈ A ↔ (r ∘ g) x ∈ B :=
      (mem x).trans (ok sep _)
    obtain ⟨_,_,_,_,time,ht,he⟩ := h.call correct'
    exact hard (qp_denom (C := C) (hr.comp hg) time ht he
      (fun x => denom (g x)) (Wire.poly_inputSize.comp hg) ha rate)
  · intro a ha hyp u rate h
    obtain ⟨_,_,_,_,time,ht,he⟩ := h.call correct
    obtain ⟨T,dec,small⟩ := denom_little prep time ht he dx hc ha rate
    obtain ⟨U,decU,smallU⟩ := unpad_little dec small
    exact hyp U decU smallU

end DSA.Hardness.Randomized
