/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMStep

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r p q l : ℕ} {R : Rows} {m t : Mem} {I : Words}

theorem Candidates.saved (hc : Candidates R r q (states R.K) l) (hq : q < states R.K) :
    R.Saved (r+1) q l := by
  refine ⟨hc.1.trans ?_,fun h _ => hc.2 h⟩
  rw [Rows.Reach.succ]
  constructor
  · rintro ⟨p,_,hp,hs⟩
    exact ⟨hq,p,hp,hs⟩
  · rintro ⟨_,p,hp,hs⟩
    exact ⟨p,hp.lt,hp,hs⟩

theorem Rows.Saved.bound (h : R.Saved (r+1) q l) : l ≤ states R.K := by
  by_cases hl : l = 0
  · omega
  have := (h.2 hl (by omega)).1.lt
  omega

def Filled (R : Rows) (m : Mem) (r : ℕ) :=
  ∀ s ≤ r, ∀ q < states R.K, R.Saved s q (m (cell R s q))

def Along (R : Rows) (m : Mem) (r q : ℕ) :=
  ∀ j < q, R.Saved (r+1) j (m (cell R (r+1) j))

theorem Filled.stable (h : Filled R m r) (g : Keep l m t) : Filled R t r := by
  intro s hs q hq
  rw [g.after _ (by unfold cell; omega)]
  exact h s hs q hq

theorem Along.stable (h : Along R m r q) (g : Keep l m t) : Along R t r q := by
  intro j hj
  rw [g.after _ (by unfold cell; omega)]
  exact h j hj

structure Cursor (B : ℕ) (R : Rows) (n r q : ℕ) (m : Mem) : Prop where
  env : Env R n m
  cap : Enough B R n
  next : r < R.N
  old : Filled R m r
  row : m 7 = r
  new : m 8 = q

theorem Cursor.stable (h : Cursor B R n r q m) (g : Keep 9 m t) : Cursor B R n r q t :=
  ⟨h.env.stable g,h.cap,h.next,h.old.stable g,(g.before _ (by decide)).trans h.row,
    (g.before _ (by decide)).trans h.new⟩

def predecessors := zero 9 ▷ scan 10 (reg 4) tryOld
def predCost (K : ℕ) := 1+(1+(states K*(tryCost K+1+1)+1))

theorem Cursor.find (h : Cursor B R n r q m) (hq : q < states R.K) :
    ∃ t, Runs B I predecessors m t (predCost R.K) ∧ Keep 9 m t ∧ R.Saved (r+1) q (t 9) := by
  let A (p : ℕ) (t : Mem) := Keep 9 m t ∧ t 10 = p ∧ Candidates R r q p (t 9)
  have hi : A 0 (write (write m 9 0) 10 0) := by
    refine ⟨(Keep.write (l := 9) m 9 0).update _ _,write_eq ..,?_⟩
    simp [write,Candidates]
  have hb (p : ℕ) (_ : p ≤ states R.K) (t : Mem) (ht : A p t) :
      t 10 = p ∧ Term B I t (reg 4) (states R.K) :=
    ⟨ht.2.1,register (h.stable ht.1).env.states⟩
  have hg (p : ℕ) (hp : p < states R.K) (t : Mem) (ht : A p t) :
      ∃ v, Runs B I tryOld t v (tryCost R.K) ∧ v 10 = p ∧ A (p+1) (write v 10 (p+1)) := by
    have hu := h.stable ht.1
    have hc : Control B R n r p q t := ⟨hu.env,h.cap,h.next,hu.row,hu.new,ht.2.1⟩
    obtain ⟨v,hv,hw,ev,he⟩ := hc.extend (I := I) (hu.old _ le_rfl _ hp) hp ht.2.2
    exact ⟨v,hv,ev,(ht.1.trans hw).update _ _,write_eq ..,
      by rw [write_ne (by decide : 9 ≠ 10)];exact he⟩
  obtain ⟨u,hu,ha,_,hf⟩ := scanning A hb h.cap.room hg hi
  have hz := (lit (B := B) (I := I) (m := m) 0).assign 9 (Nat.zero_le _)
  exact ⟨_,hz.seq hu,ha,hf.saved hq⟩

def commit := set (index (reg 7 + E.lit 1) (reg 8)) (reg 9)
def nextCell := predecessors ▷ commit
def cellCost (K : ℕ) := predCost K + 1

theorem Env.save (h : Env R n m) (r q v : ℕ) : Env R n (write m (cell R r q) v) := by
  refine ⟨h.toConfig.copy (fun i hi => write_ne (by unfold cell; omega) _ _),?_⟩
  intro s hs j hj
  rw [write_ne (by unfold slot cell; omega),write_ne (by unfold slot cell;omega)]
  exact h.stream _ hs _ hj

theorem Filled.save (h : Filled R m r) (q v : ℕ) :
    Filled R (write m (cell R (r+1) q) v) r := by
  intro s hs j hj
  rw [write_ne (cell_lt (by omega : s < r+1) hj).ne]
  exact h _ hs _ hj

theorem Along.save (h : Along R m r q) (hv : R.Saved (r+1) q l) :
    Along R (write m (cell R (r+1) q) l) r (q+1) := by
  intro j hj
  by_cases he : j = q
  · subst j
    rw [write_eq]
    exact hv
  rw [write_ne (by unfold cell;omega)]
  exact h j (by omega)

theorem Cursor.save (h : Cursor B R n r q m) (hq : q < states R.K) (ha : Along R m r q) :
    ∃ t, Runs B I nextCell m t (cellCost R.K) ∧ Env R n t ∧ t 7 = r ∧ t 8 = q ∧
      Filled R t r ∧ Along R t r (q+1) := by
  obtain ⟨v,hv,hk,hs⟩ := h.find (I := I) hq
  have hg := h.stable hk
  have hi := ((register (B := B) (I := I) hg.row).add (lit 1)).index_term
    (register hg.new) hg.env.toConfig
  have hh := hi.save (register rfl) (hs.bound.trans h.cap.room)
  refine ⟨_,hv.seq hh,hg.env.save ..,?_,?_,hg.old.save _ _,(ha.stable hk).save hs⟩
  · rw [write_ne (by unfold cell;omega),hg.row]
  · rw [write_ne (by unfold cell;omega),hg.new]

end DSA.RAM.Exact
