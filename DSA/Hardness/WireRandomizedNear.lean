/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RandomizedNear
public import DSA.Hardness.WireRandomized
public import DSA.Hardness.WireSharp

@[expose] public section

/-!
# Sharp exponents for one randomized call

From a near-linear image bound on the nth power of the parameter,
derive the corresponding power and logarithmic exclusions. The
hardness assumption counts occurring variables and clauses in the
original width-three SAT instance.
-/

namespace DSA.Hardness.Wire.Randomized
open DSA.Hardness.Randomized
open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open Triples ClauseInput Filter Asymptotics

abbrev MeasuredBudget (sep : Set Query → Prop) (ν : Query → ℕ) :=
  DSA.Hardness.Randomized.Budget encQuery ν sep

abbrev PeakBudget (sep : Set Query → Prop) := MeasuredBudget sep (fun x => x.2.1)

abbrev RestrictedBudget (H : Finset ℕ → Prop) := MeasuredBudget (SeparatesOn H) Prod.fst

structure SharpRate (budget : (ℕ → ℝ) → Prop) (n q : ℕ) : Prop where
  power : TimeTransfer.SH satTime → ∀ {e : ℝ}, 0 ≤ e → e < n → ∀ {u : ℕ → ℝ},
    u =O[atTop] TimeTransfer.power e → ¬ budget u
  logarithmic : ∀ {a : ℝ}, 0 ≤ a → TimeTransfer.LogHard satTime a → ∀ {u : ℕ → ℝ},
    u =o[atTop] (fun k : ℕ => (k : ℝ)^n / (TimeTransfer.lg k)^((q : ℝ)+a)) → ¬ budget u

theorem SharpRate.saving {budget : (ℕ → ℝ) → Prop} {n q : ℕ}
    (b : SharpRate budget n q) (sh : TimeTransfer.SH satTime) {η : ℝ} (pos : 0 < η) (upper : η ≤ n)
    {u : ℕ → ℝ} (hu : u =O[atTop] TimeTransfer.power (n-η)) : ¬ budget u :=
  b.power sh (sub_nonneg.mpr upper) (sub_lt_self _ pos) hu

variable {sep : Set Query → Prop} {ν : Query → ℕ} {n q : ℕ}

private theorem image_call {u : ℕ → ℝ} (image : ImageBound sep ν n q)
    (budget : MeasuredBudget sep ν u) :
    ∃ (r : CNF ℕ → Query) (α : Type) (out : α ↪ List Bool) (solve : Query → ProbComp α)
      (test : Query × α → Bool), ComputableInPolyTime r encCNF encQuery ∧
      Exp solve encQuery out (u ∘ ν) ∧ ComputableInPolyTime test (encProd encQuery out) encBool ∧
      (∀ φ, Success (solve (r φ)) (fun y => (φ ∈ KSAT 3 ↔ test (r φ,y) = true))) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ φ, (ν (r φ))^n ≤ K * size φ * (Nat.clog 2 (size φ))^q := by
  obtain ⟨r,hr,h⟩ := image
  have witness : ∃ A, sep A := by
    obtain ⟨_,_,_,_,_,_,_,su,ok⟩ := budget
    choose f hf using fun x => (su x).nonempty
    exact ⟨_,ok f hf⟩
  obtain ⟨A,hA⟩ := witness
  obtain ⟨K,hK,b⟩ := (h A hA).2
  have ok {B} (hs : sep B) (φ : CNF ℕ) : φ ∈ KSAT 3 ↔ (r ∘ satInput) φ ∈ B :=
    (satInput_iff φ).trans ((h B hs).1 _)
  obtain ⟨_,_,_,_,time,ht,he⟩ := DSA.Hardness.Randomized.Budget.call budget ok
  refine ⟨_,_,_,_,_,hr.comp poly_satInput,time,ht,he,K,hK,?_⟩
  intro φ
  simpa only [Function.comp_apply,satInput_size] using b (satInput φ)

theorem sharpRate (image : ImageBound sep ν n q) (hn : 0 < n) :
    SharpRate (MeasuredBudget sep ν) n q where
  power := by
    intro sh e he lt u hu budget
    obtain ⟨_,_,_,_,_,hr,time,ht,ok,_,hK,b⟩ := image_call image budget
    apply near_sh hr time ht ok b hK hn he lt hu
    intro δ hδ hu T dec small
    obtain ⟨U,decU,smallU⟩ := unpad_big dec small
    exact sh δ hδ hu U decU smallU
  logarithmic := by
    intro a ha log u hu budget
    obtain ⟨_,_,_,_,_,hr,time,ht,ok,_,hK,b⟩ := image_call image budget
    apply near_log hr time ht ok b hK hn ha hu
    intro T dec small
    obtain ⟨U,decU,smallU⟩ := unpad_little dec small
    exact log U decU smallU

/-- All four peak bounds and all three accuracy bounds use a common
source exponent. Each solver can depend on its own family. -/
structure Sharp (q : ℕ) : Prop where
  basic : SharpRate (PeakBudget BasicShape.Separates) 1 (q+1)
  filled : SharpRate (PeakBudget Fill.Separates) 1 (q+1)
  small_grid : SharpRate (PeakBudget (SeparatesOn GridProgram.smallPalette)) 1 q
  large_grid : SharpRate (PeakBudget (SeparatesOn GridProgram.largePalette)) 1 (q+1)
  arity : ∀ t, SharpRate (RestrictedBudget (few t)) (t+2) q
  three : SharpRate (RestrictedBudget (fun H => H = {5,6,32})) 2 q
  six : SharpRate (RestrictedBudget (fun H => H = {5,6,7,12,24,48})) 2 (q+2)

theorem sharp (h : NearSource q) : Sharp q := by
  obtain ⟨f,L,p,b,gap,near⟩ := h
  have basic : ImageBound BasicShape.Separates (fun x => x.2.1) 1 (q+1) :=
    ⟨_,poly_reduce (multiplier L p b) gap.time,fun _ sep =>
      ⟨fun φ => (BasicShape.reduction gap sep φ).2.2.1,near.peak _⟩⟩
  exact {
    basic := sharpRate basic (by decide)
    filled := sharpRate (Fill.peak_image gap near) (by decide)
    small_grid := sharpRate (near.small_grid gap) (by decide)
    large_grid := sharpRate (near.large_grid gap) (by decide)
    arity := fun t => sharpRate (near.arity_image gap t) (Nat.succ_pos _)
    three := sharpRate (near.three gap) (by decide)
    six := sharpRate (near.six gap) (by decide) }

end DSA.Hardness.Wire.Randomized
