/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMSave
public import DSA.ExactRAMBack

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r p q : ℕ} {R : Rows} {m t : Mem} {I : Words}

def updateRow := scan 8 (reg 4) nextCell
def rowCost (K : ℕ) := 1+(states K*(cellCost K+1+1)+1)

theorem Filled.advance (h : Filled R m r) (ha : Along R m r (states R.K)) : Filled R m (r+1) := by
  intro s hs q hq
  by_cases hu : s = r+1
  · subst s; exact ha _ hq
  exact h s (by omega) _ hq

theorem update_row (e : Enough B R n) (h : Env R n m) (hr : r < R.N)
    (hi : m 7 = r) (hf : Filled R m r) :
    ∃ t, Runs B I updateRow m t (rowCost R.K) ∧ Env R n t ∧ t 7 = r ∧ Filled R t (r+1) := by
  let A (q : ℕ) (t : Mem) := Cursor B R n r q t ∧ Along R t r q
  have hw (m : Mem) (i : ℕ) := Keep.write (l := 8) m 8 i
  have hh : A 0 (write m 8 0) := by
    refine ⟨⟨h.stable (hw m 0),e,hr,hf.stable (hw m 0),?_,write_eq ..⟩,?_⟩
    · simp [write,hi]
    · intro j hj;omega
  have hb (q : ℕ) (_ : q ≤ states R.K) (t : Mem) (ht : A q t) :
      t 8 = q ∧ Term B I t (reg 4) (states R.K) := ⟨ht.1.new,register ht.1.env.states⟩
  have hg (q : ℕ) (hq : q < states R.K) (t : Mem) (ht : A q t) :
      ∃ v, Runs B I nextCell t v (cellCost R.K) ∧ v 8 = q ∧ A (q+1) (write v 8 (q+1)) := by
    obtain ⟨v,hv,hu,ev,eq,hi',ha⟩ := ht.1.save (I := I) hq ht.2
    have hk := hw v (q+1)
    exact ⟨_,hv,eq,⟨hu.stable hk,e,hr,hi'.stable hk,
      (hk.before 7 (by decide)).trans ev,write_eq ..⟩,ha.stable hk⟩
  obtain ⟨u,hu,ha,hg'⟩ := scanning A hb e.room hg hh
  exact ⟨_,hu,ha.env,ha.row,ha.old.advance hg'⟩

def Blank (R : Rows) (m : Mem) := ∀ q < states R.K, m (cell R 0 q) = 0

theorem Blank.stable {l : ℕ} (h : Blank R m) (g : Keep l m t) : Blank R t := by
  intro q hq
  rw [g.after _ (by unfold cell;omega),h _ hq]

theorem Blank.first (h : Blank R m) : Filled R (write m (cell R 0 0) 1) 0 := by
  intro r hr q hq
  have : r = 0 := by omega
  subst r
  refine ⟨?_,fun _ h => by omega⟩
  by_cases he : q = 0
  · subst q; rw [write_eq];exact iff_of_true (by decide) .start
  rw [write_ne (by unfold cell;omega),h _ hq]
  exact iff_of_false (by simp) (by intro u; cases u; contradiction)

def seed := set (.lit 18) (.lit 1)
def forward := seed ▷ scan 7 (reg 1) updateRow
def forwardCost (R : Rows) := 1+(1+(R.N*(rowCost R.K+1+1)+1))

theorem forward_run (e : Enough B R n) (h : Env R n m) (hz : Blank R m) :
    ∃ t, Runs B I forward m t (forwardCost R) ∧ Env R n t ∧ Filled R t R.N := by
  let A (r : ℕ) (t : Mem) := Env R n t ∧ t 7 = r ∧ Filled R t r
  have hw (m : Mem) (i : ℕ) := Keep.write (l := 7) m 7 i
  have hh : A 0 (write (write m (cell R 0 0) 1) 7 0) :=
    ⟨(h.save 0 0 1).stable (hw _ _),write_eq ..,hz.first.stable (hw _ _)⟩
  have hb (r : ℕ) (_ : r ≤ R.N) (t : Mem) (ht : A r t) :
      t 7 = r ∧ Term B I t (reg 1) R.N := ⟨ht.2.1,register ht.1.rows⟩
  have hg (r : ℕ) (hr : r < R.N) (t : Mem) (ht : A r t) :
      ∃ v, Runs B I updateRow t v (rowCost R.K) ∧ v 7 = r ∧ A (r+1) (write v 7 (r+1)) := by
    obtain ⟨v,hv,hu,ev,hi⟩ := update_row (I := I) e ht.1 hr ht.2.1 ht.2.2
    exact ⟨_,hv,ev,hu.stable (hw _ _),write_eq ..,hi.stable (hw _ _)⟩
  obtain ⟨u,hu,ha,_,hf⟩ := scanning A hb e.rows hg hh
  have he : cell R 0 0 = 18 := by simp [cell]
  have hs : Runs B I seed m (write m (cell R 0 0) 1) 1 := by
    rw [he]
    exact (lit 1).assign 18 e.one
  exact ⟨_,hs.seq hu,ha,hf⟩

end DSA.RAM.Exact
