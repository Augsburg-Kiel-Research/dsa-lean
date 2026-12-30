/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Wire
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Comparing binary rational answers to the target height

A ratio is given by two binary natural numbers. Normalization is
unnecessary. The correctness statements assume positive denominators.
For a placement the tests run over the input job positions, so equal
job triples retain distinct placement coordinates.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Ratio := ℕ × ℕ
abbrev encRatio := encProd encNat encNat
abbrev encPlacement := encList encRatio

noncomputable def value (x : Ratio) : ℝ := x.1 / (x.2 : ℝ)

noncomputable def placement (s : List Job) (y : List Ratio) (i : Fin s.length) : ℝ :=
  value (y.getD i.val (0,1))

def checkValue (d K : ℕ) (x : Ratio) := decide (d*x.1 ≤ (d+1)*K*x.2)

def checkTop (d K h : ℕ) (x : Ratio) :=
  decide (d*(x.1 + h*x.2) ≤ (d+1)*K*x.2)

def checkPlacement (d K : ℕ) (s : List Job) (y : List Ratio) :=
  (List.range s.length).all fun i =>
    checkTop d K (s.getD i (0,0,0)).2.2 (y.getD i (0,1))

theorem checkTop_iff {d : ℕ} (hd : 0 < d) (K h : ℕ) (x : Ratio) (hx : 0 < x.2) :
    checkTop d K h x = true ↔ value x + h ≤ (1+1/(d : ℝ))*K := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hx' : (0 : ℝ) < x.2 := by exact_mod_cast hx
  have hl : (value x + h) * (d*x.2 : ℝ) = d*((x.1 : ℝ) + h*x.2) := by
    unfold value
    field_simp
  have hr : ((1+1/(d : ℝ))*K) * (d*x.2 : ℝ) = (d+1 : ℝ)*K*x.2 := by
    field_simp
  rw [checkTop,decide_eq_true_eq,← mul_le_mul_iff_left₀ (mul_pos hd' hx'),hl,hr]
  norm_cast

theorem checkValue_iff {d : ℕ} (hd : 0 < d) (K : ℕ) (x : Ratio) (hx : 0 < x.2) :
    checkValue d K x = true ↔ value x ≤ (1+1/(d : ℝ))*K := by
  simpa only [checkTop,checkValue,zero_mul,add_zero,Nat.cast_zero] using checkTop_iff hd K 0 x hx

theorem checkPlacement_iff {d : ℕ} (hd : 0 < d) (K : ℕ) (s : List Job) (y : List Ratio)
    (hy : ∀ x ∈ y, 0 < x.2) :
    checkPlacement d K s y = true ↔
      ∀ i : Fin s.length, placement s y i + (s.get i).2.2 ≤ (1+1/(d : ℝ))*K := by
  have pos (i : ℕ) : 0 < (y.getD i (0,1)).2 := by
    by_cases h : i < y.length
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
      exact hy _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
      decide
  have eq (i : Fin s.length) : s.getD i.val (0,0,0) = s.get i := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    rfl
  rw [checkPlacement,List.all_eq_true]
  constructor
  · intro test i
    have h := test i.val (List.mem_range.mpr i.isLt)
    rw [eq i] at h
    exact (checkTop_iff hd K _ _ (pos _)).mp h
  · intro tops i hi
    let j : Fin s.length := ⟨i,List.mem_range.mp hi⟩
    rw [show s.getD i (0,0,0) = s.get j from eq j]
    exact (checkTop_iff hd K _ _ (pos _)).mpr (tops j)

variable {α : Type} {e : α ↪ List Bool} {d K h : α → ℕ} {v : α → Ratio}

theorem poly_checkValue (hd : ComputableInPolyTime d e encNat)
    (hK : ComputableInPolyTime K e encNat) (hv : ComputableInPolyTime v e encRatio) :
    ComputableInPolyTime (fun z => checkValue (d z) (K z) (v z)) e encBool :=
  binary_le' (binary_mul' hd hv.fst')
    (binary_mul' (binary_mul' (binary_add' hd (const 1)) hK) hv.snd')

theorem poly_checkTop (hd : ComputableInPolyTime d e encNat)
    (hK : ComputableInPolyTime K e encNat) (hh : ComputableInPolyTime h e encNat)
    (hv : ComputableInPolyTime v e encRatio) :
    ComputableInPolyTime (fun z => checkTop (d z) (K z) (h z) (v z)) e encBool :=
  binary_le' (binary_mul' hd (binary_add' hv.fst' (binary_mul' hh hv.snd')))
    (binary_mul' (binary_mul' (binary_add' hd (const 1)) hK) hv.snd')

theorem poly_checkPlacement {s : α → List Job} {y : α → List Ratio}
    (hd : ComputableInPolyTime d e encNat) (hK : ComputableInPolyTime K e encNat)
    (hs : ComputableInPolyTime s e (encList (encProd encNat (encProd encNat encNat))))
    (hy : ComputableInPolyTime y e encPlacement) :
    ComputableInPolyTime (fun z => checkPlacement (d z) (K z) (s z) (y z)) e encBool := by
  refine allWithInput (test := fun z i =>
    checkTop (d z) (K z) ((s z).getD i (0,0,0)).2.2 ((y z).getD i (0,1)))
    (range.comp hs.length_list') ?_
  have input := fst e encUnary
  have i := snd e encUnary
  exact poly_checkTop (hd.comp input) (hK.comp input)
    (listGetDWithInput (hs.comp input) i (0,0,0)).snd'.snd'
    (listGetDWithInput (hy.comp input) i (0,1))

end DSA.Hardness.Wire
