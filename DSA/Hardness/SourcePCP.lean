/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SourceSAT
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT

@[expose] public section

/-!
# An unconditional source for the storage gap

Use the arithmetic PCP, for which the clause bound is polynomial
in the number of clauses after splitting. The nearly linear variant
of the source theorem is separate from this argument.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL Cslib.Complexity

def beta : ℚ := 1 / (3*2^77)

theorem arithmetic_source : ∃ f L p, GapMap f L p beta := by
  obtain ⟨f,L,p,hf,hy,hn,hs⟩ := exists_polynomial_clause_reduction_SAT_GapThreeSAT
  rw [yes_GapThreeSAT] at hy
  refine ⟨f,L,p,by norm_num [beta],by norm_num [beta],hf,fun φ h => hy h,?_,hs⟩
  intro φ h
  have n := (mem_no_GapThreeSAT (by norm_num : (1:ℝ)-1/(3*2^77) < 1)).mp (hn h)
  refine ⟨n.1,?_⟩
  simpa only [beta,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,
    sub_sub_cancel] using n.2

end DSA.Hardness.Triples.ClauseInput
