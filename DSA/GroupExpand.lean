/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupEnv

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

variable {P Q : ℕ → Prop}

variable {u : Call ι} {S : Finset ι}

def extend := nodeCode ▷ record
def expand := extend ▷ push 2 ▷ push 1
def openCost (C : Config ι B) (c : Call ι) :=
  C.nodeCost c + (6*Catalogue.amount (C.children c).partialOut + 11)
def expense (C : Config ι B) (c : Call ι) :=
  openCost C c + (fee C.R (C.children c).right + fee C.R (C.children c).left)

theorem fits_fork (hf : Fits Y c.todo.length C.N) (hg : Legal C r A c) :
    Fits (combine Y (C.children c).partialOut)
      ((C.children c).left.todo.length+(C.children c).right.todo.length) C.N :=
  hf.step (by rw [← add_assoc];exact hg.child_lengths.le) (by rw [← add_assoc];exact hg.balanced)

theorem Env.extend (h : Env C Y x m) (hv : Exact.Valid B I) (hf : Fits Y c.todo.length C.N)
    (hg : Legal C (r+1) A c) (p : Loaded C c m) :
    ∃ n, Runs B I Frames.extend m n (openCost C c) ∧ Fixed C.N C.R x m n ∧
      Env C (combine Y (C.children c).partialOut) x n ∧ rowStable C c m n ∧
      Payload C (C.children c).left 0 1 n ∧ RowsAt C (C.children c).left n ∧
      Payload C (C.children c).right 0 2 n ∧ RowsAt C (C.children c).right n := by
  obtain ⟨v,hu,ha,he,hr⟩ := nodeCode_spec I hv h.bound hg h.inputs p
  have hh := Fixed.zone x ha
    (by unfold required constants nodeRegs classRegs cutRegs routeRegs rankRegs fitRegs sendRegs;intros;omega)
    (by unfold protectedCol nodeCols classCols routeCols rankCols fitCols sendCols;intros;omega)
  have hj := log_zone ha h.output hf
    (by unfold nodeRegs classRegs cutRegs routeRegs rankRegs fitRegs sendRegs;intros;omega)
    (by unfold nodeCols classCols routeCols rankCols fitCols sendCols;intros;omega)
  obtain ⟨n,hn,hd,hj'⟩ := record_spec C.R I hv (remains_small hu hv h.bound)
    hj he.chunk (hf.space hg.output.1 hg.output.2) C.count
  have he' := Fixed.zone x hd (by unfold required constants recordRegs;intros;omega)
    (by unfold protectedCol recordCols;intros;omega)
  have hs := hh.trans he'
  have hw := hu.seq hn
  have hp := (hd.reg 57 (by decide) (by unfold recordRegs;decide)).trans
    ((ha.reg 57 (by decide) (by unfold nodeRegs classRegs cutRegs routeRegs rankRegs fitRegs sendRegs;decide)).trans h.cursor)
  obtain ⟨_,hl,ht,_⟩ := hg.fork
  obtain ⟨pl,rl⟩ := left he
  obtain ⟨pr,rr⟩ := right he
  have hn' (i : ι) := hd.col 1 (by decide) (by unfold recordCols;decide) (small_slot (C.tags i) _)
  have hb : afterTmp C.N C.R ≤ B := h.base ▸ h.bound 58
  exact ⟨n,hw,hs,⟨remains_small hw hv h.bound,hs.inputs h.inputs,hj',hs.base.trans h.base,hp,
    fun j hj => (hd.after (hb.trans hj)).trans ((ha.after (hb.trans hj)).trans (h.free j hj))⟩,
    fun i hi => (hn' i).trans (hr i (fun e => hi (hg.remainder.subset e))),
    log_stable hd hl pl,fun i hi => (hn' i).trans (rl i hi),
    log_stable hd ht pr,fun i hi => (hn' i).trans (rr i hi)⟩

theorem Env.expand (h : Env C Y x m) (hv : Exact.Valid B I) (hf : Fits Y c.todo.length C.N)
    (hx : afterTmp C.N C.R ≤ x) (hb : x+basePtr C.N C.R+basePtr C.N C.R ≤ B)
    (hg : Legal C (r+1) A c) (p : Loaded C c m) :
    ∃ n, Runs B I Frames.expand m n (expense C c) ∧ Fixed C.N C.R x m n ∧
      Env C (combine Y (C.children c).partialOut) (x+basePtr C.N C.R+basePtr C.N C.R) n ∧
      rowStable C c m n ∧ Saved C (C.children c).left (x+basePtr C.N C.R) n ∧
      Saved C (C.children c).right x n := by
  obtain ⟨v,hu,ha,he,hs,pl,rl,pr,rr⟩ := h.extend hv hf hg p
  obtain ⟨_,hl,hr,_⟩ := hg.fork
  obtain ⟨n,hn,hd,he',hh,ht,hw⟩ := save_both he hv (fits_fork hf hg) hx hb hl hr pl rl pr rr
  have hu' := hu.seq hn
  exact ⟨n,hu',ha.trans hd,he',fun i hi => (hw i).trans (hs i hi),hh,ht⟩

end Frames
end DSA.RAM.Grouping
