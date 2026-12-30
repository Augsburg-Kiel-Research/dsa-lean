/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireBasicShape
public import DSA.Hardness.WireResults

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Complexity Filter Asymptotics

/-- The extra restrictions on the basic family preserve the common
accuracy constant for all the conclusions of `Wire.main`. -/
theorem main_with_shape :
    ∃ C : ℕ, BasicShape.Conclusions C ∧ Conclusions C ∧ Transfer.Conclusions Fill.Separates C ∧
      ∀ two : Bool, Transfer.Conclusions (Round.Separates two) C := by
  obtain ⟨_,_,_,h⟩ := arithmetic_source
  exact ⟨_,BasicShape.conclusions h,conclusions h,Fill.conclusions h,fun two => Round.conclusions two h⟩

namespace BasicShape

theorem approximation (hyp : SH) :
    ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ u, u =O[atTop] TimeTransfer.shRate C δ →
      ¬ Budget u := by
  obtain ⟨C,result,_⟩ := main_with_shape
  exact ⟨C,result.positive,fun _ lo hi _ hu => result.approximation hyp lo hi hu⟩

/-- The same bound rules out both rational answers on the intersection
of `Valid` and `Shape`, even for different solvers. -/
theorem value_placement (hyp : SH) :
    ∃ C : ℕ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ u, u =O[atTop] TimeTransfer.shRate C δ →
      (∀ v, GoodValue v → ¬ Bit.Exp v encQuery encRatio (u ∘ Prod.fst)) ∧
      (∀ y, GoodPlacement y → ¬ Bit.Exp y encQuery encPlacement (u ∘ Prod.fst)) := by
  obtain ⟨C,hC,excluded⟩ := approximation hyp
  refine ⟨C,hC,fun δ lo hi u hu => ?_⟩
  have bound := excluded δ lo hi u hu
  exact ⟨fun _ => no_value bound,fun _ => no_placement bound⟩

end BasicShape
end DSA.Hardness.Wire
