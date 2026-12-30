/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionTapeProgram

/-!
# Composition of the integer reduction

The constructed instance depends only on the input. Recovery works
for any rational placement of that instance and any approximation
factor. The specified height is allowed to be real.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Machine Machine.SweepTape
open Turing.MultiTapeTM

variable {g : TinySolver}

theorem reduction_spec (hg : TinySpec g) (hm : NominalComparison) :
    IntegerSpec (construct g) (restore g) := by
  intro n hn X ε hε h1
  obtain ⟨P,hc,hp⟩ := catalogOf_spec hg hm X hε h1
  obtain ⟨hi,hk,hb,hs⟩ := rounded_size hε hp.minimum hp.peak
  let G := grid (Sweep.D (ε/8)) (precision_large hε)
  refine ⟨P.m,G.rounded P.Z,hp.positive,hp.count,construct_eq hε hc,
    ⟨_,hi,fun i => G.round_pos _⟩,hk,hb,hs,?_⟩
  intro a ha y C hy
  exact ⟨_,_,restore_eq hc y,solution hp hε ha hy⟩

theorem from_compressor (hg : TinySpec g)
    (ht : ComputableInPolyTime g tinyCode (encList blockCode)) (hm : NominalComparison) :
    IntegerReduction :=
  ⟨construct g,restore g,construct_time ht,restore_time ht,reduction_spec hg hm⟩

end DSA.Reduction
