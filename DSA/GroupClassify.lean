/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupInputFrame

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ}
variable [Fintype ι] [DecidableEq ι]
variable {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Box (active mem_touching mem_changing)
open DSA.Box.Auxiliary (mem_persistent persist_le)
open Finset

def classify := cutCode ▷ route ▷ Cohort.cohort

def classRegs (j : ℕ) := cutRegs j ∨ routeRegs j ∨ rankRegs j
def classCols (j : ℕ) := routeCols j ∨ rankCols j

def Config.classCost (C : Config ι B) (c : Call ι) :=
  cutCost C.H c.past.moving.length +
    (19*c.todo.length+9+Cohort.cost C.N C.s C.H (C.batch c).length)

structure Classified (C : Config ι B) (c : Call ι) (m : Mem) : Prop where
  cut : Code C.w (C.cut c) (m 38)
  left : Column m 17 44 C.tag (C.children c).left.todo
  right : Column m 18 45 C.tag (C.children c).right.todo
  groups : Cohort.Output C.tag (C.residual c) (C.groups c) m

theorem classify_spec (I : Words) (hm : Small B m) (hg : Legal C (r+1) A c)
    (hi : InputFields C m) (h : Loaded C c m) :
    ∃ n, Runs B I classify m n (C.classCost c) ∧
      Preserves C.N C.R classRegs classCols m n ∧ Classified C c n := by
  obtain ⟨u,hu,ha,hp⟩ := cutCode_spec I (h.changes hg hi) hg.low hg.high h.high
    (hm _) (hm _) (hm _) (hg.time hi) hg.ready.tracks.nodup C.small.pos hi.level hi.mark
  rw [hi.horizon] at hu
  have hw := cut_region C.N C.R ha
  have hi' := hi.keep hw (by unfold constants cutRegs;intros;omega) (by simp [noCol])
  have h' := h.keep hg hw (by unfold entryRegs cutRegs;intros;omega) (by simp [noCol])
  obtain ⟨v,hv,hb,hc,hl,hr⟩ := route_spec I (h'.inputs hg hi') hp
  have hw' := route_region C.R hb (C.length hg.ready.records)
  have hv' := hi'.keep hw' (by unfold constants routeRegs;intros;omega)
    (by unfold routeCols;intros;omega)
  have hp' := hw'.code hp (by decide) (by unfold routeRegs;decide)
  obtain ⟨t,ht,he,ho⟩ := Cohort.spec I C.small.peak C.small.pos hg.batch
    (C.active_batch c) (fun i _ => C.tags i) C.scale C.unit
    (basePtr_lower C.N C.R) C.cap hv'.scale hv'.horizon hv'.count hv'.cube hv'.sixth
    hc.len hv'.base hc.arr (fun i _ => hv'.height i) (fun i _ => hv'.start i)
    (fun i _ => hv'.stop i) (fun i _ => hv'.first i) (fun i _ => hv'.limit i)
  have ht' := cohort_region he
  have hs := hu.seq (hv.seq ht)
  have ll : (C.children c).left.todo.length ≤ C.N :=
    C.length ((hg.ready.records.filter _).filter _)
  have lr : (C.children c).right.todo.length ≤ C.N :=
    C.length ((hg.ready.records.filter _).filter _)
  refine ⟨t,hs,?_,ht'.code hp' (by decide) (by unfold rankRegs;decide),?_,?_,ho⟩
  · exact (hw.join (hw'.join ht')).mono (fun _ h => h)
      (fun _ h => h.resolve_left (by simp [noCol]))
  · exact hl.stable ht' (by decide) (by decide) (by unfold rankRegs;decide)
      (by unfold rankCols;decide) ll
  · exact hr.stable ht' (by decide) (by decide) (by unfold rankRegs;decide)
      (by unfold rankCols;decide) lr

end DSA.RAM.Grouping
