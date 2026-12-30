/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionOptimum
public import DSA.ReductionTapeRaw
public import DSA.SweepTinySolver

@[expose] public section

/-!
# Reduction before the search

Theorem 2 of Jansen and Mömke, [Hexagon 2612.11505v1](https://hexagonmath.org/2612.11505v1).

The construction returns a single instance of positive integer heights.
Both machines compute the unary accuracy parameter from binary input.
Recovery is polynomial also in the size of the supplied placement.
-/

namespace DSA.Reduction
open Machine Turing.MultiTapeTM

def reduceToIntegers : Construction := construct Tiny.solve
def recoverFromIntegers : Recovery := restore Tiny.solve

theorem integer_spec : IntegerSpec reduceToIntegers recoverFromIntegers :=
  reduction_spec Tiny.solve_spec nominal_comparison

theorem construction_time :
    ComputableInPolyTime reduceToIntegers roundInputCode (encList rowCode) :=
  construct_time Tiny.solve_time

theorem recovery_time :
    ComputableInPolyTime recoverFromIntegers recoveryCode outputCode :=
  restore_time Tiny.solve_time

/-- A real packing of the integer instance can always be replaced by
a rational one before invoking the recovery machine. -/
theorem real_input_floor {m : ℕ} {Z : Instance (Fin m)} {h : Fin m → ℕ} (hi : Z.Integral h)
    {a : ℝ} {y : Fin m → ℝ} {C : ℝ} (hy : Z.Approx a y C) :
    Z.Approx a (fun i => ((⌊y i⌋₊ : ℚ) : ℝ)) C := by
  refine ⟨?_,hy.2⟩
  simpa only [Rat.cast_natCast] using hi.floor_fits hy.1

theorem rational_optimum_exists {m : ℕ} (Z : Instance (Fin m)) :
    ∃ y : Fin m → ℚ, ∃ C : ℝ, Z.Approx 1 (fun i => (y i : ℝ)) C := by
  obtain ⟨C,y,_,hf,ho⟩ := Z.rationalSearch_optimal
    (Finset.nodup_toList (Finset.univ : Finset (Fin m))) (by simp)
  exact ⟨y,C,hf,fun T hT => by simpa using ho T hT⟩

end DSA.Reduction

namespace DSA

/-- One integer instance, including size bounds and approximation transfer. -/
theorem reduction_before_search : Reduction.IntegerReduction :=
  ⟨Reduction.reduceToIntegers,Reduction.recoverFromIntegers,
    Reduction.construction_time,Reduction.recovery_time,Reduction.integer_spec⟩

/-- Construction and recovery on binary tapes, charging for the
conversion of the precision parameter as well. -/
theorem reduction_on_tapes : Reduction.IntegerTapeReduction :=
  Reduction.on_tapes reduction_before_search

end DSA
