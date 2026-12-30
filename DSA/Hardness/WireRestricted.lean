/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireAnswerQuery
public import DSA.Hardness.Heights

@[expose] public section

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM

/-!
## A separating test for a specified family of inputs

The test need only work on the stated domain. Computations are
total on binary records, including records that fail the promise.
-/

def palette (s : List Job) : Finset ℕ := (s.map (fun j => j.2.2)).toFinset

theorem Prints.palette {I : Type} [Fintype I] {P : Prefix I} {s : List Job}
    (h : Prints (job P) s) : Wire.palette s = P.heights := by
  obtain ⟨l,_,all,rfl⟩ := h
  ext n
  simp [Wire.palette,job,all,Function.comp_def]

structure Restricted (D : Finset ℕ → Prop) (x : Query) : Prop where
  proper : Proper x.2.2
  positive : 0 < x.1
  peak : (read x.2.2 proper).peak = x.2.1
  heights : D (palette x.2.2)

variable {D : Finset ℕ → Prop}

theorem Prints.restricted {I : Type} [Fintype I] {P : Prefix I} {s : List Job}
    {d K : ℕ} (h : Prints (job P) s) (hd : 0 < d) (hk : P.input.peak = K)
    (ht : D P.heights) : Restricted D (d,K,s) :=
  ⟨h.proper,hd,(h.peak h.proper).trans hk,h.palette.symm ▸ ht⟩

def SeparatesOn (D : Finset ℕ → Prop) (A : Set Query) : Prop :=
  ∀ x : Query, ∀ h : Restricted D x,
    ((read x.2.2 h.proper).Feasible x.2.1 → x ∈ A) ∧
    (x ∈ A → (read x.2.2 h.proper).Feasible ((1+1/(x.1 : ℝ))*x.2.1))

theorem Prints.separates {I : Type} [Fintype I] {P : Prefix I} {s : List Job} {g : ℝ}
    {d K : ℕ} {Y : Prop} {A : Set Query} (h : Prints (job P) s) (hd : 0 < d)
    (hk : P.input.peak = K) (hp : D P.heights) (sep : SeparatesOn D A)
    (hy : Y → ∃ y, P.Packed y K)
    (hn : ¬Y → ∀ H, P.input.Feasible H → g ≤ H)
    (lt : (1+1/(d : ℝ))*K < g) : Y ↔ (d,K,s) ∈ A := by
  have good := h.restricted hd hk hp
  constructor
  · intro yes
    obtain ⟨_,fit⟩ := hy yes
    exact (sep _ good).1 ((h.feasible good.proper _).mpr ⟨_,fit⟩)
  · intro acc
    by_contra no
    have feas := (h.feasible good.proper _).mp ((sep _ good).2 acc)
    exact (not_lt_of_ge (hn no _ feas)) lt

def TestsFor (sep : Set Query → Prop) {α : Type} (out : α ↪ List Bool) (f : Query → α) : Prop :=
  ∃ test : Query × α → Bool, ComputableInPolyTime test (encProd encQuery out) encBool ∧
    sep {x | test (x,f x) = true}

theorem tests_value {v : Query → Ratio}
    (good : ∀ x : Query, ∀ hx : Restricted D x, 0 < (v x).2 ∧
      ValueEstimate (read x.2.2 hx.proper) (1+1/(x.1 : ℝ)) (value (v x))) :
    TestsFor (SeparatesOn D) encRatio v := by
  refine ⟨_,poly_valueTest,?_⟩
  intro x hx
  obtain ⟨pos,⟨y,fit⟩,bound⟩ := good x hx
  have eq : valueTest x (v x) = true ↔ value (v x) ≤ (1+1/(x.1 : ℝ))*x.2.1 :=
    checkValue_iff hx.positive _ _ pos
  exact ⟨fun h => eq.mpr (bound _ h),fun h => ⟨y,fit.mono (eq.mp h)⟩⟩

theorem tests_placement {y : Query → List Ratio}
    (good : ∀ x : Query, ∀ hx : Restricted D x, (∀ v ∈ y x, 0 < v.2) ∧
      ∃ H, (read x.2.2 hx.proper).Approx (1+1/(x.1 : ℝ)) (placement x.2.2 (y x)) H) :
    TestsFor (SeparatesOn D) encPlacement y := by
  refine ⟨_,poly_placementTest,?_⟩
  intro x hx
  obtain ⟨pos,H,fit,bound⟩ := good x hx
  have eq : placementTest x (y x) = true ↔ ∀ i, placement x.2.2 (y x) i +
      (read x.2.2 hx.proper).height i ≤ (1+1/(x.1 : ℝ))*x.2.1 := by
    simpa only [placementTest,read,Rat.cast_natCast] using
      checkPlacement_iff hx.positive x.2.1 x.2.2 (y x) pos
  constructor
  · intro h
    exact eq.mpr fun i => (fit.top i).trans (bound _ h)
  · intro h
    refine ⟨placement x.2.2 (y x),?_,fit.bottom,eq.mp h,fit.sep⟩
    positivity

end DSA.Hardness.Wire
