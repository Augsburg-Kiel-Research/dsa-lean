/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BitGeneral
public import CslibFrontier.Computability.Probabilistic.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

@[expose] public section

/-!
# Worst-case clock and two-sided error

A finite-control machine has a uniform random bit tape as long as its
clock. It must halt even on tapes on which the answer is wrong. The
deterministic reduction and answer test do not resample the solver.
-/

namespace DSA.Hardness.Randomized

open Cslib Cslib.Probability Turing.MultiTapeTM TimeTransfer Filter Asymptotics
open Bit (budget factor clock length_le_budget factor_le_budget clock_bound_exp)
open scoped ENNReal

variable {α β γ : Type}

/-- Operational reading of the randomized clock on explicit tapes. -/
theorem coin_tapes {e : α ↪ List Bool} {out : β ↪ List Bool}
    {t : α → ℕ} {program : α → ProbComp β} (h : ComputesInTimeOn e out t program) :
    ∃ (k : ℕ) (σ : Type) (_ : Finite σ) (M : Turing.MultiTapePTM k Bool σ),
      ∀ x, (ProbComp.eval (program x)).map out =
        (BitString.uniformList (t x)).map (fun tape => M.runClosedCoins tape (e x)) ∧
        ∀ tape : List Bool, tape.length = t x →
          (M.runClosedConfigFromCoins tape (M.initialConfig (e x))).tapes.state = none := by
  obtain ⟨k,σ,fin,M,run⟩ := h
  refine ⟨k,σ,fin,M,fun x => ⟨(run x).1.trans (M.eval_runClosed_eq_map_coins _ _),?_⟩⟩
  intro tape ht
  have hs := M.runClosedConfigFromCoins_mem_support tape (M.initialConfig (e x))
  rw [ht] at hs
  exact (run x).2 _ hs

def Success (p : ProbComp γ) (good : γ → Prop) : Prop :=
  (2/3 : ℝ≥0∞) ≤ (ProbComp.eval p).toOuterMeasure {y | good y}

theorem Success.mono {p : ProbComp γ} {good good' : γ → Prop}
    (h : Success p good) (hf : ∀ y, good y → good' y) : Success p good' :=
  le_trans h (MeasureTheory.measure_mono (fun y hy => hf y hy))

theorem Success.map {p : ProbComp γ} {good : γ → Prop} {good' : β → Prop}
    {f : γ → β} (h : Success p good) (hf : ∀ y, good y → good' (f y)) :
    Success (f <$> p) good' := by
  unfold Success
  rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply]
  exact h.mono hf

theorem Success.nonempty {p : ProbComp γ} {good : γ → Prop}
    (h : Success p good) : ∃ y, good y := by
  by_contra! hno
  have he : {y | good y} = ∅ := by ext y; simp [hno y]
  unfold Success at h
  rw [he, MeasureTheory.measure_empty] at h
  exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 2/3)) h

def Exp (f : β → ProbComp γ) (mid : β ↪ List Bool) (out : γ ↪ List Bool)
    (g : β → ℝ) : Prop :=
  ∃ k c : ℕ, ∃ t : β → ℕ,
    (∀ y, (t y : ℝ) ≤ c * (2^(g y) * ((mid y).length + 2 : ℝ)^k) + c) ∧
      ComputesInTimeOn mid out t f

def Decides (A : Set α) (e : α ↪ List Bool) (μ : α → ℕ) (T : Time) : Prop :=
  ∃ alg : α → ProbComp Bool, ComputesInTimeOn e encBool (fun x => T (μ x) (e x).length) alg ∧
    ∀ x, Success (alg x) (fun b => (x ∈ A ↔ b = true))

variable {e : α ↪ List Bool} {mid : β ↪ List Bool} {out : γ ↪ List Bool}
    {r : α → β} {f : β → ProbComp γ} {test : β × γ → Bool} {μ : α → ℕ}
    {g : β → ℝ} {h rate : ℕ → ℝ} {A : Set α}

private theorem run_bound {k c : ℕ} {t : β → ℕ} {L : α → ℕ}
    (ht : ∀ y, (t y : ℝ) ≤ c * (2^(g y) * ((mid y).length + 2 : ℝ)^k) + c)
    (bound : ∀ x, g (r x) ≤ |h (μ x)|)
    (len : PolyBounded L (fun x => (mid (r x)).length))
    (fac : PolyBounded L (fun x => factor (h (μ x)))) :
    PolyBounded L (fun x => t (r x)) := by
  refine (((PolyBounded.const c).mul (fac.mul ((len.add (.const 2)).pow k))).add
    (.const c)).mono ?_
  intro x
  have cmp : (2:ℝ)^(g (r x)) ≤ (factor (h (μ x)) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (bound x)).trans (Nat.le_ceil _)
  have le : (t (r x) : ℝ) ≤ c * ((factor (h (μ x)) : ℝ) *
      ((mid (r x)).length + 2 : ℝ)^k) + c :=
    (ht _).trans (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cmp (by positivity)) (Nat.cast_nonneg _)) le_rfl)
  exact_mod_cast le

theorem transfer
    (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, Success (f (r x)) (fun y => (x ∈ A ↔ test (r x,y) = true)))
    (bound : ∀ x, g (r x) ≤ |h (μ x)|) :
    ∃ c d : ℕ, Decides A e μ (clock c d h) := by
  let L (x : α) := budget (h (μ x)) (e x).length
  have hn : PolyBounded L (fun x => (e x).length) :=
    PolyBounded.self.mono (fun _ => length_le_budget _ _)
  have fac : PolyBounded L (fun x => factor (h (μ x))) :=
    PolyBounded.self.mono (fun _ => factor_le_budget _ _)
  obtain ⟨tr,sr,htr,_,hmr⟩ := hr.exists_bounds
  obtain ⟨a,b,ha⟩ := polynomiallyBounded_iff_le.mp htr
  have prep : PolyBounded L (fun x => tr (e x).length) := ((PolyBounded.const a).mul ((hn.add (.const 1)).pow b)).mono (fun x => ha (e x).length)
  have len : PolyBounded L (fun x => (mid (r x)).length) := prep.mono (fun x => hmr.length_le x)
  obtain ⟨k,c,t,htime,hm⟩ := hf
  have run := run_bound htime bound len fac
  obtain ⟨c₀,d₀,c₁,d₁,post⟩ := ComputesInTimeOn.exists_polyOverhead_map_with
    (keep:=id) (ComputableInPolyTime.bitsFrame mid) ht
  have machine := (post t f hm).preprocess hmr
  have first := ((PolyBounded.const c₀).mul ((len.add (.const 1)).pow d₀)).add run
  have last := (((PolyBounded.const 2).mul first).add
      ((PolyBounded.const c₁).mul ((first.add (.const 1)).pow d₁))).add (.const 4)
  have cost := (((PolyBounded.const 2).mul prep).add last).add (.const 4)
  obtain ⟨u,v,hcost⟩ := cost.exists_le
  refine ⟨u,v,_,machine.mono hcost,fun x => (he x).map (fun _ z => z)⟩

theorem little_transfer
    (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, Success (f (r x)) (fun y => (x ∈ A ↔ test (r x,y) = true)))
    (bound : ∀ x, g (r x) ≤ |h (μ x)|) (hl : h =o[atTop] rate) :
    ∃ T, Decides A e μ T ∧ LittleTime T rate := by
  obtain ⟨c,d,hd⟩ := transfer hr hf ht he bound
  exact ⟨_,hd,_,hl.abs_left.const_mul_left _,clock_bound_exp c d h⟩

theorem big_transfer
    (hr : ComputableInPolyTime r e mid) (hf : Exp f mid out g)
    (ht : ComputableInPolyTime test (encProd mid out) encBool)
    (he : ∀ x, Success (f (r x)) (fun y => (x ∈ A ↔ test (r x,y) = true)))
    (bound : ∀ x, g (r x) ≤ |h (μ x)|) (hl : h =O[atTop] rate) :
    ∃ T, Decides A e μ T ∧ BigTime T rate := by
  obtain ⟨c,d,hd⟩ := transfer hr hf ht he bound
  exact ⟨_,hd,_,hl.abs_left.const_mul_left _,clock_bound_exp c d h⟩

end DSA.Hardness.Randomized
