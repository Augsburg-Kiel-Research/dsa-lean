/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMFibers
public import DSA.GroupCohortRAMBack

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {f : ι → ℕ}


variable [DecidableEq ι]

def sortedKeys := fillKey (row 11 (label (reg 16)))
def arrange := grid ▷ markList ▷ byKey sortedKeys

def arrangeCost (k cap : ℕ) :=
  rankCost k cap + rankCost k cap + (markCost k cap + sortCost k cap)

def tmp (d : ℕ) := geom d ∨ d = 11

theorem arrange_spec (I : Words) (h : Input D m) :
    ∃ t, Runs B I arrange m t (arrangeCost D.xs.length D.cap) ∧ Frame D tmp m t ∧
      Stored D (finalKey D) t ∧ InOrder D t (stream D) ∧
      (cells D).Pairwise (fun a b => priority D a < priority D b) := by
  obtain ⟨u,hu,h₁,g⟩ := grid_spec I h
  obtain ⟨v,hv,h₂,hm⟩ := markList_spec I g
  have gv : Grid D v := ⟨g.input.preserve h₂ (by decide),fun b =>
    (g.values b).preserve h₂ (by cases b <;> decide)⟩
  have hh (i : ι) (hi : i ∈ D.xs) : mark D i ≤ D.cap :=
    (mark_le hi).trans (D.limit.trans D.small)
  have hc (v' : Mem) (hf : Frame D Empty v v') (j) (hj : j < D.xs.length) (hj' : v' 16 = j) :
      Term B I v' (row 11 (label (reg 16))) (mark D D.xs[j]) :=
    (at_loc ((gv.safe hf).input.label (register hj') hj) 11).get
      ((hf.col (by decide) id (D.tag_lt _ (List.getElem_mem hj))).trans (hm _ (List.getElem_mem hj)))
  obtain ⟨t,ys,ht,h₃,hk,ho,hp,hs⟩ := sortKey_spec gv hh hc
  have he : ys = stream D := by
    refine List.Perm.eq_of_pairwise ?_ hs (stream_order g) (hp.trans (stream_perm D).symm)
    intro i j _ _ h h'
    unfold By at h h'
    omega
  subst ys
  exact ⟨t,hu.seq (hv.seq ht),((h₁.mono fun _ h => .inl h).trans
    (h₂.mono fun _ h => .inr h)).trans (h₃.any _),hk,ho,priority_order g⟩
end DSA.RAM.Grouping.Cohort
