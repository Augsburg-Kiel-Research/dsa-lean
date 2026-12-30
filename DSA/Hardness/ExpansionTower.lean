/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The tower and its estimates adapt CslibFrontier's Expander/Tower.lean
and Expander/AffineTower.lean. Vertices are indexed at every level.
-/
module

public import CslibFrontier.Foundations.Combinatorics.Expander.AffinePlane
public import CslibFrontier.Foundations.Combinatorics.Expander.Zigzag
public import CslibFrontier.Foundations.Combinatorics.Expander.Tensor
public import CslibFrontier.Foundations.Combinatorics.Expander.Power
public import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
## An indexed arithmetic expander tower

Use the arithmetic base of the pinned CSLib Frontier library. After
each zig-zag step number the vertices by a product of finite ordinals.
This leaves the rotation executable and makes the final size adjustment
a calculation with quotients and remainders.
-/

namespace DSA.Hardness.Expansion
open Cslib Cslib.RotationMap

section Tower
variable {B D : Type} {b : ℕ} (H : RotationMap B D) (name : B ≃ Fin b)
  (ports : B ≃ (Fin 2 → D × D))

def tower : (i : ℕ) → RotationMap (Fin (b^(i+1))) (D × D)
  | 0 => ((H.pow 2).relabel (finTwoArrowEquiv D)).reindex
      (name.trans (finCongr (pow_one b).symm))
  | i+1 => ((((tower i).pow 2).relabel ports.symm).zigzag H).reindex
      (((Equiv.refl _).prodCongr name).trans
        (finProdFinEquiv.trans (finCongr (pow_succ b (i+1)).symm)))

/-- Compute one entry from a supplied previous-level lookup function.
The two reads are consecutive steps of the squared graph. No previous
levels beyond the lookup table enter this update. -/
def update (i : ℕ)
    (read : Fin (b^(i+1)) × (D × D) → Fin (b^(i+1)) × (D × D))
    (p : Fin (b^(i+2)) × (D × D)) : Fin (b^(i+2)) × (D × D) :=
  let enc : Fin (b^(i+1)) × B ≃ Fin (b^(i+2)) :=
    ((Equiv.refl _).prodCongr name).trans
      (finProdFinEquiv.trans (finCongr (pow_succ b (i+1)).symm))
  let v := enc.symm p.1
  let a := H.rot (v.2,p.2.1)
  let q := ports a.1
  let r := read (v.1,q 0)
  let s := read (r.1,q 1)
  let ret := ports.symm (Fin.snoc (Fin.snoc (Fin.tail (Fin.tail q)) s.2) r.2)
  let z := H.rot (ret,p.2.2)
  (enc (s.1,z.1),(z.2,a.2))

theorem tower_update (i : ℕ) (p : Fin (b^(i+2)) × (D × D)) :
    (tower H name ports (i+1)).rot p =
      update H name ports i (tower H name ports i).rot p := rfl

theorem tower_le [Fintype B] [Fintype D] (bound : H.spectralExpansion ≤ 1/5)
    (i : ℕ) : (tower H name ports i).spectralExpansion ≤ 2/5 := by
  have pos := H.spectralExpansion_nonneg
  have sq := pow_le_pow_left₀ pos bound 2
  induction i with
  | zero =>
    rw [tower, spectralExpansion_reindex, spectralExpansion_relabel]
    exact (H.spectralExpansion_pow_le 2).trans (sq.trans (by norm_num))
  | succ i ih =>
    rw [tower, spectralExpansion_reindex]
    refine (spectralExpansion_zigzag_le _ _).trans ?_
    rw [spectralExpansion_relabel]
    have h := (tower H name ports i).spectralExpansion_pow_le 2
    have := pow_le_pow_left₀ (tower H name ports i).spectralExpansion_nonneg ih 2
    linarith

end Tower

section Base
variable (K : Type)

abbrev Point := K × K
abbrev PlaneBase := ((Point K × Point K) × Point K) × Point K

def pair {q : ℕ} (f : K ≃ Fin q) : Point K ≃ Fin (q*q) :=
  (f.prodCongr f).trans finProdFinEquiv

def baseName {q : ℕ} (f : K ≃ Fin q) : PlaneBase K ≃ Fin (q^8) :=
  let p := pair K f
  let two := (p.prodCongr p).trans finProdFinEquiv
  let three := (two.prodCongr p).trans finProdFinEquiv
  (three.prodCongr p).trans (finProdFinEquiv.trans (finCongr (by ring)))

def basePorts : PlaneBase K ≃ (Fin 2 → Point K × Point K) :=
  (Equiv.prodAssoc _ _ _).trans (finTwoArrowEquiv _).symm

variable [Field K]

def base : RotationMap (PlaneBase K) (Point K) :=
  (((affinePlane K).tensor (affinePlane K)).zigzag (affinePlane K)).zigzag (affinePlane K)

theorem base_le [Fintype K] (hK : 256 ≤ Fintype.card K) :
    (base K).spectralExpansion ≤ 1/5 := by
  have hr : Real.sqrt (1 / Fintype.card K) ≤ (1 : ℝ) / 16 := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
    have card : (256 : ℝ) ≤ Fintype.card K := by exact_mod_cast hK
    linarith
  have ht := (affinePlane K).spectralExpansion_tensor_le (affinePlane K)
  rw [max_self] at ht
  have h₁ := ((affinePlane K).tensor (affinePlane K)).spectralExpansion_zigzag_le (affinePlane K)
  have h₂ := (((affinePlane K).tensor (affinePlane K)).zigzag
    (affinePlane K)).spectralExpansion_zigzag_le (affinePlane K)
  have h := (spectralExpansion_affinePlane_le K).trans hr
  have := pow_le_pow_left₀ (affinePlane K).spectralExpansion_nonneg h 2
  unfold base
  linarith

end Base

def radix : ℕ := 257^8
def branching : ℕ := 257^4
def degree : ℕ := radix*branching

def fieldIndex : ZMod 257 ≃ Fin 257 := (ZMod.finEquiv 257).toEquiv.symm

def pairIndex : Point (ZMod 257) × Point (ZMod 257) ≃ Fin branching :=
  let p := pair _ fieldIndex
  (p.prodCongr p).trans (finProdFinEquiv.trans (finCongr (by decide)))

def indexed (i : ℕ) : RotationMap (Fin (radix^(i+1))) (Fin branching) :=
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  (tower (base _) (baseName _ fieldIndex) (basePorts _) i).relabel pairIndex

theorem indexed_le (i : ℕ) : (indexed i).spectralExpansion ≤ 2/5 := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have h := tower_le (base (ZMod 257)) (baseName _ fieldIndex) (basePorts _)
    (base_le (ZMod 257) (by rw [ZMod.card]; decide)) i
  exact (spectralExpansion_relabel _ pairIndex).trans_le h

end DSA.Hardness.Expansion
