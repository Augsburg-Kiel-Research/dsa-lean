/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupConsequences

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

theorem Classified.feed (h : Classified C c m)
    (hi : InputFields C m) (hm : Small B m) :
    Feed C.X C.s C.N B C.tag (C.residual c) m :=
  ⟨h.groups.length,h.groups.rows,fun i _ => C.tags i,fun i _ => hi.height i,
    fun _ _ => hm _⟩

theorem Classified.keep (h : Classified C c m) (hg : Legal C (r+1) A c)
    (ha : Preserves C.N C.R P Q m n)
    (hp : ∀ i, i = 38 ∨ i = 44 ∨ i = 45 ∨ i = 5 ∨ i = 14 ∨ i = 15 → ¬P i)
    (hq : ∀ i, i = 17 ∨ i = 18 ∨ i = 5 ∨ i = 7 ∨ i = 8 → ¬Q i) :
    Classified C c n := by
  obtain ⟨_,hl,hr,_⟩ := hg.fork
  have he := hg.volume
  have hv := hg.active_len
  have hn : (C.groups c).flatten.length ≤ C.N := by omega
  have hu : (C.residual c).length ≤ C.N := by omega
  refine ⟨ha.code h.cut (by decide) (hp _ (by decide)),
    h.left.stable ha (by decide) (by decide) (hp _ (by decide)) (hq _ (by decide))
      (C.length hl.ready.records),
    h.right.stable ha (by decide) (by decide) (hp _ (by decide)) (hq _ (by decide))
      (C.length hr.ready.records),?_⟩
  refine ⟨(ha.reg _ (by decide) (hp _ (by decide))).trans h.groups.length,?_,
    (ha.reg _ (by decide) (hp _ (by decide))).trans h.groups.count,
    (ha.reg _ (by decide) (hp _ (by decide))).trans h.groups.total,?_,?_⟩
  · intro j hj
    exact (ha.col _ (by decide) (hq _ (by decide))
      (small_slot (hj.trans_le hu) _)).trans (h.groups.rows j hj)
  · intro j hj
    exact (ha.col _ (by decide) (hq _ (by decide))
      (small_slot (hj.trans_le hn) _)).trans (h.groups.labels j hj)
  · intro j hj
    have hh := hj
    rw [Cohort.numbers_length] at hh
    exact (ha.col _ (by decide) (hq _ (by decide))
      (small_slot (hh.trans_le hn) _)).trans (h.groups.numbers j hj)

omit [DecidableEq ι] in
theorem InputFields.classify (h : InputFields C m) (ha : Preserves C.N C.R classRegs classCols m n) :
    InputFields C n := h.keep ha (by unfold constants classRegs cutRegs routeRegs rankRegs;intros;omega)
      (by unfold classCols routeCols rankCols;intros;omega)

theorem Loaded.classify (h : Loaded C c m) (hg : Legal C r A c)
    (ha : Preserves C.N C.R classRegs classCols m n) : Loaded C c n :=
  h.keep hg ha (by unfold entryRegs classRegs cutRegs routeRegs rankRegs;intros;omega)
    (by unfold entryCols classCols routeCols rankCols;intros;omega)

theorem Classified.previous (h : Classified C c m) (hg : Legal C r A c)
    (hi : InputFields C m) (hm : Small B m) (hl : Loaded C c m) (I : Words) :
    ∃ n, Runs B I stackCode m n (stackCost C.R c.past.moving.length (C.residual c).length) ∧
      Preserves C.N C.R fitRegs fitCols m n ∧ n 1 = (C.table c).count ∧
      (∀ i ∈ c.past.moving++C.residual c, n (loc 1 (C.tag i)) = (C.table c).row i) ∧
      ∀ i ∉ C.residual c, n (loc 1 (C.tag i)) = m (loc 1 (C.tag i)) := by
  have ht (i : ι) : C.X.height i ≤ C.τ^18 :=
    (C.small.tiny i).trans (pow_le_pow_of_le_one C.small.pos.le
      (by linarith [C.small.small]) (by decide))
  obtain ⟨n,hn,ha,hc,hw,he⟩ := stack_partial I hm hi.rows hl.count hg.count
    (hl.stock hg hi) hi.capacity C.scale hl.moving (h.feed hi hm) ht C.count hg.fit
  exact ⟨n,hn,stack_region ha,hc,hw,he⟩

end DSA.RAM.Grouping
