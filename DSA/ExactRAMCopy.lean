/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMSelect

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r j : ℕ} {S : Stream} {m t : Mem}

structure Copy (S : Stream) (n r j : ℕ) (m : Mem) : Prop where
  pre : Prefix S n r m
  dest : m 8 = dest S r S.K
  index : m 9 = j
  done : ∀ k < j, m (slot S.rows (r+1) k) = S.rows.id (r+1) k ∧
    m (slot S.rows (r+1) k+1) = S.rows.ht (r+1) k

theorem Copy.stable (h : Copy S n r j m) (g : Keep 10 m t) : Copy S n r j t := by
  refine ⟨h.pre.stable g.mono,(g.before _ (by decide)).trans h.dest,
    (g.before _ (by decide)).trans h.index,?_⟩
  intro k hk
  rw [g.after _ (by unfold slot;omega),g.after _ (by unfold slot;omega)]
  exact h.done k hk

theorem Copy.written (h : Copy S n r j m) {a v : ℕ}
    (hu : a = slot S.rows (r+1) j ∨ a = slot S.rows (r+1) j+1) :
    Copy S n r j (write m a v) := by
  have ha : 16 ≤ a := by unfold slot at *;omega
  have he (i : ℕ) (hi : i < 16) := write_ne (by omega : i ≠ a) m v
  refine ⟨⟨h.pre.cfg.copy (fun i hi => he i (by omega)),?_,?_,
    (he 7 (by decide)).trans h.pre.row⟩,(he 8 (by decide)).trans h.dest,
    (he 9 (by decide)).trans h.index,?_⟩
  · intro s hs k hk
    have := slot_lt (k := j) (by omega : s < r+1) hk
    rw [write_ne (by unfold slot at *;omega),write_ne (by unfold slot at *;omega)]
    exact h.pre.old _ hs _ hk
  · intro q hq
    rw [write_ne (by unfold slot cell at *;omega),h.pre.blank _ hq]
  intro k hk
  rw [write_ne (by unfold slot at *;omega),write_ne (by unfold slot at *;omega)]
  exact h.done _ hk

def updated := set (.lit 10) (lookup 4) ▷ set (.lit 11) (lookup 5)
def retained := set (.lit 10) (tag (reg 7) (reg 9)) ▷ set (.lit 11) (ht (reg 7) (reg 9))
def pick := branch .equal (reg 9) (reg 8) updated retained

theorem Copy.pick (h : Copy S n r j m) (hs : S.Short B) (hr : r < S.N) (hj : j < S.K) :
    ∃ t, Runs B (S.data n) Exact.pick m t 3 ∧ Copy S n r j t ∧
      t 10 = S.rows.id (r+1) j ∧ t 11 = S.rows.ht (r+1) j := by
  have hb := register (B := B) (I := S.data n) h.index
  have ht := hb.equal (register h.dest)
  unfold Exact.pick
  by_cases he : j = Exact.dest S r S.K
  · have hg := edit_second (B := B) (n := n) h.pre.row hr
    have hu := hg.assign 10 (hs r hr).2.1
    have hw := Keep.write (l := 10) m 10 (S.change r).2.1
    have hi := edit_last (B := B) (n := n) (h.stable hw).pre.row hr
    have hv := hi.assign 11 (hs r hr).2.2
    have hp := ht.use (c := updated) (d := retained) he (hu.seq hv)
    refine ⟨_,hp,h.stable (hw.update 11 _),?_⟩
    change j = target S.K (S.line r) (S.change r).1 S.K at he
    simp [write,Stream.rows,Stream.line,patch,he]
  have hl := (register h.pre.row).slot_term hb h.pre.cfg
  have hc := hl.get (h.pre.old _ le_rfl _ hj).1
  have hu := hc.assign 10 (hs.line_bound hr.le j).1
  have hw := Keep.write (l := 10) m 10 (S.rows.id r j)
  have hc' := h.stable hw
  have hk := ((register (B := B) (I := S.data n) hc'.pre.row).slot_term
    (register hc'.index) hc'.pre.cfg).add (lit 1)
  have hy := hk.get (hc'.pre.old _ le_rfl _ hj).2
  have hv := hy.assign 11 (hs.line_bound hr.le j).2
  have hp := ht.miss (c := updated) (d := retained) he (hu.seq hv)
  refine ⟨_,hp,h.stable (hw.update 11 _),?_⟩
  change j ≠ target S.K (S.line r) (S.change r).1 S.K at he
  simp [write,Stream.rows,Stream.line,patch,he]

def position := spot (reg 7 + E.lit 1) (reg 9)
def putPair := set position (reg 10) ▷ set (position + E.lit 1) (reg 11)
def copySlot := pick ▷ putPair

theorem Copy.place (h : Copy S n r j m) (hs : S.Short B) (hr : r < S.N) (hj : j < S.K) :
    ∃ t, Runs B (S.data n) copySlot m t 5 ∧ t 9 = j ∧ Copy S n r (j+1) (write t 9 (j+1)) := by
  obtain ⟨t,ht,hu,ha,hb⟩ := h.pick hs hr hj
  let a := slot S.rows (r+1) j
  let v := write t a (S.rows.id (r+1) j)
  let w := write v (a+1) (S.rows.ht (r+1) j)
  have hv : Copy S n r j v := hu.written (.inl rfl)
  have hw : Copy S n r j w := hv.written (.inr rfl)
  have hp (m : Mem) (hm : Copy S n r j m) : Term B (S.data n) m position a :=
    ((register hm.pre.row).add (lit 1)).slot_term (register hm.index) hm.pre.cfg
  have hh : v 11 = S.rows.ht (r+1) j := by
    unfold v
    rw [write_ne (by unfold a slot;omega),hb]
  have hz := (hp t hu).save (register ha) (hs.line_bound hr j).1
  have hl := ((hp v hv).add (lit 1)).save (register hh) (hs.line_bound hr j).2
  have hd := ht.seq (hz.seq hl)
  have hi := Keep.write (l := 9) w 9 (j+1)
  refine ⟨w,hd,hw.index,hw.pre.stable hi.mono,(hi.before _ (by decide)).trans hw.dest,
    write_eq ..,?_⟩
  intro k hk
  rw [hi.after _ (by unfold slot;omega),hi.after _ (by unfold slot;omega)]
  by_cases he : k = j
  · subst k
    unfold w v a
    rw [write_ne (by omega),write_eq,write_eq]
    exact ⟨rfl,rfl⟩
  exact hw.done k (by omega)

end DSA.RAM.Exact
