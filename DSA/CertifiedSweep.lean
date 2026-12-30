/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ComparisonTheorem
public import DSA.BoxMachinePack
public import DSA.SweepCompression

@[expose] public section

/-!
# From a tiny-request compressor to the unrestricted theorem

The packing subroutine computes the internal offsets of a shared cell.
The comparison hypothesis applies to arbitrary feasible heights and
depends only on the input. All remaining data are computed on tape.
-/

namespace DSA.Machine.SweepTape
open Turing.MultiTapeTM

theorem certifiedPacking : LocalSpec Boxing.Layers.solve :=
  fun Z a C xs ha h1 _ hn hx => Boxing.Layers.solve_spec Z Fin.valEmbedding a C xs ha h1 hn hx

theorem comparison : Comparison := by
  intro n hn X ε _ _
  exact Parameters.Trial.ranked_comparison X ε

theorem from_compressor {g : TinySolver} (hg : TinySpec g)
    (ht : ComputableInPolyTime g tinyCode (encList blockCode)) : Unrestricted :=
  unrestricted certifiedPacking (compression hg) Boxing.Layers.solve_time
    (assemble_time ht) comparison

end DSA.Machine.SweepTape
