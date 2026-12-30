/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireNearPCP
public import DSA.Hardness.WireSharp

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


/-- Compile a nearly linear inverse-polylogarithmic gap graph and
use the resulting uniform exponent in all seven quantitative bounds. -/
theorem InitialGraph.sharp (hg : InitialGraph) : ∃ q, Sharp q := by
  obtain ⟨f,L,p,q,gap,near⟩ := hg.source
  exact ⟨q,Wire.sharp ⟨f,L,p,ClauseInput.beta,gap,near⟩⟩

end DSA.Hardness.Wire
