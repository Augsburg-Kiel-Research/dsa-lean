/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectProgram
public import DSA.PivotTape

@[expose] public section

/-!
# Search under bounded reuse

The input contains the binary integers and rationals q and ε and
the normalized job records. The parts, exceptions, comparison packing
and its height are absent. The code at the output gives a rational
height and one rational bottom per original job, in input order.

For absolute constants A, b and c the bit bound is
c · 2^((2qd)^(Aq)) · (L+1)^b with d = ⌈1/ε⌉. Both q and d are read or
computed from the original tape. The bound includes the generation
of the unary workspace and the final cleanup.
-/

namespace DSA
open Project Machine Turing.MultiTapeTM

theorem bounded_reuse_on_tapes :
    ∃ f, Project.Code.Correct f ∧
      Project.Code.Time Project.Code.depthOf Project.Code.precision f := by
  obtain ⟨A,hA,h⟩ := Project.Code.enough
  exact ⟨Project.Code.machine A,Project.Code.machine_correct hA h,Project.Code.machine_time hA⟩

namespace Project

theorem Code.Correct.approx {f : Tape → Tape} (hf : Code.Correct f)
    {n : ℕ} (X : Instance (Fin n)) (p : Params) (hp : X.peak = 1)
    (ht : Pivot.run (rows X,p.η,p.h,p.b,p.q) = true) :
    ∃ (B : ℚ) (z : Fin n → ℚ), f (Code.input X p) = Code.resultCode (B,List.ofFn z) ∧
      X.Approx (1+p.ε) (fun i => (z i : ℝ)) B := by
  obtain ⟨B,z,he,hz,hb⟩ := hf X p hp
  refine ⟨B,z,he,hz,?_⟩
  rintro T ⟨y,hy⟩
  obtain ⟨P⟩ := (Pivot.pivot_test.2 X p).2.2 ht y T hy
  exact hb hy P

end Project

/-- After computing the parameters, the polynomial-time test suffices
for an unconditional approximation guarantee. Covering all medium jobs
with q slots is a special case. -/
theorem bounded_reuse_test_on_tapes :
    ComputableInPolyTime Pivot.run Pivot.inputCode encBool ∧
    ∃ f, Project.Code.Time Project.Code.depthOf Project.Code.precision f ∧
    ∀ {n : ℕ} (X : Instance (Fin n)) (p : Params), X.peak = 1 →
      let accept := Pivot.run (rows X,p.η,p.h,p.b,p.q) = true
      (∀ T : Finset ℚ, T.card ≤ p.q →
        (∀ i, p.h < X.height i → X.height i ≤ p.η → Pivot.hit X T i) → accept) ∧
      (accept → ∃ (B : ℚ) (z : Fin n → ℚ),
        f (Project.Code.input X p) = Project.Code.resultCode (B,List.ofFn z) ∧
          X.Approx (1+p.ε) (fun i => (z i : ℝ)) B) := by
  obtain ⟨f,hf,ht⟩ := bounded_reuse_on_tapes
  exact ⟨Pivot.pivot_test.1,f,ht,fun X p hp =>
    ⟨(Pivot.pivot_test.2 X p).2.1,hf.approx X p hp⟩⟩

end DSA
