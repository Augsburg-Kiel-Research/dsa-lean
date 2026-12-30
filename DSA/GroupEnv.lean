/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupDiary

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

structure Env (C : Config ι B) (Y : Answer) (x : ℕ) (m : Mem) : Prop where
  bound : Small B m
  inputs : InputFields C m
  output : Journal Y m
  base : m 58 = afterTmp C.N C.R
  cursor : m 57 = x
  free : ∀ j, B ≤ j → m j = 0

structure Saved (C : Config ι B) (c : Call ι) (x : ℕ) (m : Mem) : Prop where
  data : Payload C c x 0 m
  rows : RowsAt C c m

omit [DecidableEq ι] in
theorem Below.rows (h : Below x m n) (hx : afterTmp C.N C.R ≤ x)
    (hr : RowsAt C c m) : RowsAt C c n :=
  fun i hi => (h.col hx 1 (by decide) (small_slot (C.tags i) _)).trans (hr i hi)

theorem Env.save (h : Env C Y x m) (hv : Exact.Valid B I) (hf : Fits Y l C.N)
    (hx : afterTmp C.N C.R ≤ x) (hb : x+basePtr C.N C.R ≤ B)
    (hg : Legal C r A c) (p : Payload C c 0 o m) (hr : RowsAt C c m) :
    ∃ n, Runs B I (push o) m n (fee C.R c) ∧ Below x m n ∧
      Env C Y (x+basePtr C.N C.R) n ∧ Saved C c x n := by
  obtain ⟨n,hn,ha,hp,he,hu⟩ := p.pushing hg h.bound hv hx h.cursor h.inputs.rows h.inputs.base hb
  have hh := ha.fixed hx
  exact ⟨n,hn,ha,⟨remains_small hn hv h.bound,hh.inputs h.inputs,ha.log hx h.output hf,
    hh.base.trans h.base,hp,fun j hj => (hu j hj).trans (h.free j hj)⟩,he,ha.rows hx hr⟩

theorem Env.load (h : Env C Y (x+basePtr C.N C.R) m) (hv : Exact.Valid B I) (hf : Fits Y l C.N)
    (hx : afterTmp C.N C.R ≤ x) (hg : Legal C r A c) (p : Saved C c x m) :
    ∃ n, Runs B I pop m n (fee C.R c) ∧ Fixed C.N C.R x m n ∧ Env C Y x n ∧
      Loaded C c n ∧ ∀ i, n (loc 1 (C.tag i)) = m (loc 1 (C.tag i)) := by
  obtain ⟨n,hn,ha,hp,he⟩ := popping p.data hg h.bound hv hx h.cursor h.inputs.rows h.inputs.base p.rows
  have hh := Fixed.zone x ha (by unfold required constants popRegs entryRegs;intros;omega)
    (by unfold protectedCol popCols;intros;omega)
  have hj := log_zone ha h.output hf (by unfold popRegs entryRegs;intros;omega)
    (by unfold popCols;intros;omega)
  have hb : afterTmp C.N C.R ≤ B := hx.trans ((Nat.le_add_right _ _).trans (h.cursor ▸ h.bound 57))
  exact ⟨n,hn,hh,⟨remains_small hn hv h.bound,hh.inputs h.inputs,hj,hh.base.trans h.base,hp,
    fun j hj => (ha.after (hb.trans hj)).trans (h.free j hj)⟩,he,
    fun i => ha.col 1 (by decide) (by unfold popCols;decide) (small_slot (C.tags i) _)⟩

theorem Saved.kept (h : Saved C c x m) (hg : Legal C r A c) (hu : Legal C r A u)
    (hx : afterTmp C.N C.R ≤ x) (ha : Fixed C.N C.R (x+basePtr C.N C.R) m n)
    (hr : rowStable C u m n) : Saved C c x n :=
  ⟨ha.saved h.data hg hx le_rfl,sibling hr h.rows hu hg⟩

theorem save_both (h : Env C Y x m) (hv : Exact.Valid B I) (hf : Fits Y l C.N)
    (hx : afterTmp C.N C.R ≤ x) (hb : x+basePtr C.N C.R+basePtr C.N C.R ≤ B)
    (hl : Legal C r A c) (hr : Legal C r A u)
    (pl : Payload C c 0 1 m) (rl : RowsAt C c m) (pr : Payload C u 0 2 m) (rr : RowsAt C u m) :
    ∃ n, Runs B I (push 2 ▷ push 1) m n (fee C.R u + fee C.R c) ∧
      Fixed C.N C.R x m n ∧ Env C Y (x+basePtr C.N C.R+basePtr C.N C.R) n ∧
      Saved C c (x+basePtr C.N C.R) n ∧ Saved C u x n ∧
      ∀ i, n (loc 1 (C.tag i)) = m (loc 1 (C.tag i)) := by
  obtain ⟨v,hv',ha,hv₁,hv₂⟩ := h.save hv hf hx (by omega) hr pr rr
  have hx' := hx.trans (Nat.le_add_right _ (basePtr C.N C.R))
  obtain ⟨n,hn,hd,hn₁,hn₂⟩ := hv₁.save hv hf hx' hb hl (pl.push_stable hl ha hx) (ha.rows hx rl)
  have hh := hv'.seq hn
  refine ⟨n,hh,(ha.fixed hx).trans (hd.fixed hx') (Nat.le_add_right _ _),hn₁,hn₂,
    ⟨hv₂.data.saved hr hd hx le_rfl,hd.rows hx' hv₂.rows⟩,?_⟩
  intro i
  have hj := small_slot (C.tags i) C.R
  exact (hd.col hx' 1 (by decide) hj).trans (ha.col hx 1 (by decide) hj)

end Frames
end DSA.RAM.Grouping
