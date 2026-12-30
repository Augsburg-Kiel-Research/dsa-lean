/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPreserve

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

def nodeCode := classify ▷ stackCode ▷ sendCode

def nodeRegs (j : ℕ) := classRegs j ∨ fitRegs j ∨ sendRegs j
def nodeCols (j : ℕ) := classCols j ∨ fitCols j ∨ sendCols j

def Config.nodeCost (C : Config ι B) (c : Call ι) :=
  C.classCost c + (stackCost C.R c.past.moving.length (C.residual c).length +
    sendCost (C.R+1) (c.past.moving++C.residual c).length)

structure Finished (C : Config ι B) (c : Call ι) (m : Mem) : Prop where
  jobs : Classified C c m
  lo : Code C.w c.lo (m 30)
  hi : Code C.w c.hi (m 31)
  count : m 1 = (C.table c).count
  rows : ∀ i ∈ c.past.moving++C.residual c, m (loc 1 (C.tag i)) = (C.table c).row i
  left : Column m 20 47 C.tag (C.children c).left.past.moving
  right : Column m 22 49 C.tag (C.children c).right.past.moving
  leftData : Vector m 25 (C.R+1) C.s (C.children c).left.past.mass
  rightData : Vector m 26 (C.R+1) C.s (C.children c).right.past.mass

theorem nodeCode_spec (I : Words) (hv : Exact.Valid B I) (hm : Small B m)
    (hg : Legal C (r+1) A c) (hi : InputFields C m) (h : Loaded C c m) :
    ∃ n, Runs B I nodeCode m n (C.nodeCost c) ∧
      Preserves C.N C.R nodeRegs nodeCols m n ∧ Finished C c n ∧
      ∀ i ∉ C.residual c, n (loc 1 (C.tag i)) = m (loc 1 (C.tag i)) := by
  obtain ⟨u,hu,ha,hc⟩ := classify_spec I hm hg hi h
  have hi' := hi.classify ha
  have h' := h.classify hg ha
  have hm' := remains_small hu hv hm
  obtain ⟨v,he,hb,hnum,hrows,hs⟩ := hc.previous hg hi' hm' h' I
  have hc' := hc.keep hg hb (by unfold fitRegs;intros;omega) (by unfold fitCols;intros;omega)
  have hi'' := hi'.keep hb (by unfold constants fitRegs;intros;omega) (by unfold fitCols;intros;omega)
  have hh : Vector v 24 (C.R+1) C.s c.past.mass := by
    intro i hi
    rw [hb.col 24 (by decide) (by unfold fitCols;decide) (row_slot hi.le _)]
    exact h'.mass i hi
  have hh' : Stock C.X C.tag (c.past.moving++C.residual c) (C.table c).row
      c.past.mass C.s (C.R+1) B v :=
    ⟨hi''.rows,hh,hrows,hg.number,fun i _ => hi''.height i,
      (C.length hg.merged).trans C.count,fun j _ => C.room hg.merged (hg.mass j)⟩
  have hc'' := h'.moving.stable hb (by decide) (by decide) (by unfold fitRegs;decide)
    (by unfold fitCols;decide) (C.length hg.ready.tracks.nodup)
  have hl := hb.code h'.low (by decide) (by unfold fitRegs;decide)
  have hr := hb.code h'.high (by decide) (by unfold fitRegs;decide)
  obtain ⟨z,hz,hw,hl',hr',hlm,hrm⟩ := sendCode_spec I hv (remains_small he hv hm')
    hh' (hi''.ends _) (fun i _ => (C.tags i).le.trans C.count)
    hc'' ⟨hc'.groups.length,hc'.groups.rows⟩ hl hr hc'.cut
  have hd := send_region hw (C.length hg.merged)
  have hrun := hu.seq (he.seq hz)
  have key (i : ι) := hd.col 1 (by decide) (by unfold sendCols;decide) (small_slot (C.tags i) _)
  refine ⟨z,hrun,ha.join (hb.join hd),⟨?_,hd.code hl (by decide) (by unfold sendRegs;decide),
    hd.code hr (by decide) (by unfold sendRegs;decide),
    (hd.reg 1 (by decide) (by unfold sendRegs;decide)).trans hnum,
    fun i hi => (key i).trans (hrows i hi),hl',hr',hlm,hrm⟩,?_⟩
  · exact hc'.keep hg hd (by unfold sendRegs;intros;omega) (by unfold sendCols;intros;omega)
  · intro i hi
    rw [key i,hs i hi,ha.col 1 (by decide)
      (by unfold classCols routeCols rankCols;decide) (small_slot (C.tags i) _)]

end DSA.RAM.Grouping
