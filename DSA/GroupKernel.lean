/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupKernelTime

@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Grouping Grouping.Frames
open scoped DSA.RAM.Block
variable {n d B k u x y r : ℕ} {m t : Mem} {X : Instance (Fin n)} {c : Cmd}


/-- Run the geometric reduction on the stream produced by screening,
then emit the exact integer instance and its lifting data. -/
def reduce (c : Cmd) :=
  (Init.program ▷ Frames.stage ▷ AuxCatalogue.catalogue (Bridge.serving c)) ▷ Nominal.assemble

theorem reduce_spec (hc : UnitHeap.Multi.Kernel c) : Kernel (reduce c) := by
  intro n d _ X ε he h1 hd
  let hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  let B := Init.bound n d
  let h := Init.enough n hd'
  obtain ⟨v,hv,p,h65⟩ := Init.run X hd' h rfl
  have hi := h.valid X hd'
  have hm := remains_small hv hi (fun j => Nat.zero_le _)
  obtain ⟨u,hu,ha,F,hF⟩ := p.grouped hm hi
  have hq : u 64 = Init.q d := (ha.reg 64 (by decide) (by decide)).trans p.persistent.reciprocal
  have hb : u 65 = B := (ha.reg 65 (by decide) (by decide)).trans h65
  have hs := Bridge.serving_spec hc (suitable hF rfl) hi
  obtain ⟨t,ht,ht',ho⟩ := AuxCatalogue.spec _ hF.aux hi hF.bound hF.fresh hq hb hs
  have hw := Frames.packed hF ht' ho (remains_small ht hi hF.bound)
  have st := ha.trans (Frames.auxiliary_stable ht')
  obtain ⟨A,e,z,ys,hz,hz',hf⟩ := Init.solve_packed he h1 hd p st hw (Init.data X d)
  have hall := Nominal.lead (hv.seq (hu.seq ht)) hz
  exact ⟨A,e,z,ys,_,hall,cost_bound hF rfl hz',hf⟩

end DSA.RAM.Peak.Pipeline
