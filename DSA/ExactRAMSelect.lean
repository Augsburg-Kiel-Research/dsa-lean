/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMSetup

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r j : ℕ} {S : Stream} {m t : Mem}

def dest (S : Stream) (r j : ℕ) := target S.K (S.line r) (S.change r).1 j

def matching := branch .equal (tag (reg 7) (reg 9)) (lookup 3)
def remember := set (.lit 8) (reg 9)
def probe := matching remember .skip
def select := set (.lit 8) (reg 0) ▷ scan 9 (reg 0) probe
def selectCost (K : ℕ) := 1+(1+(K*(2+1+1)+1))

theorem probe_run (e : Enough B S.rows n) (h : Prefix S n r m) (hr : r < S.N)
    (hj : j < S.K) (hi : m 9 = j) (hd : m 8 = dest S r j) :
    ∃ t, Runs B (S.data n) probe m t 2 ∧ Prefix S n r t ∧ t 9 = j ∧ t 8 = dest S r (j+1) := by
  have ha := edit_first (B := B) (n := n) h.row hr
  have hb := register (B := B) (I := S.data n) hi
  have hu := ((register h.row).slot_term hb h.cfg).get (h.old _ le_rfl _ hj).1
  have hp := hu.equal ha
  change Checks B (S.data n) m matching ((S.line r j).1 = (S.change r).1) 1 at hp
  unfold probe
  by_cases he : (S.line r j).1 = (S.change r).1
  · have hh := hp.use (d := .skip) (c := remember) he (hb.assign 8 (hj.le.trans e.count))
    have hw := Keep.write (l := 8) m 8 j
    refine ⟨_,hh,h.stable hw,by simp [write,hi],?_⟩
    rw [write_eq,dest,target,ite_eq_left he]
  · have hh := hp.miss (c := remember) he ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    exact ⟨_,hh,h,hi,by rw [dest,target,ite_eq_right he];exact hd⟩

theorem select_run (e : Enough B S.rows n) (h : Prefix S n r m) (hr : r < S.N) :
    ∃ t, Runs B (S.data n) select m t (selectCost S.K) ∧ Prefix S n r t ∧
      t 8 = dest S r S.K := by
  let A (j : ℕ) (t : Mem) := Prefix S n r t ∧ t 9 = j ∧ t 8 = dest S r j
  have hi : A 0 (write (write m 8 S.K) 9 0) := by
    refine ⟨h.stable ((Keep.write (l := 8) m 8 S.K).update _ _),write_eq ..,?_⟩
    simp [write,dest,target]
  have hb (j : ℕ) (_ : j ≤ S.K) (t : Mem) (ht : A j t) :
      t 9 = j ∧ Term B (S.data n) t (reg 0) S.K := ⟨ht.2.1,register ht.1.cfg.count⟩
  have hg (j : ℕ) (hj : j < S.K) (t : Mem) (ht : A j t) :
      ∃ v, Runs B (S.data n) probe t v 2 ∧ v 9 = j ∧ A (j+1) (write v 9 (j+1)) := by
    obtain ⟨v,hv,hu,ev,he⟩ := probe_run e ht.1 hr hj ht.2.1 ht.2.2
    exact ⟨v,hv,ev,hu.stable (Keep.write _ 9 _),write_eq ..,by simp [write,he]⟩
  obtain ⟨v,hv,ha,_,hd⟩ := scanning A hb e.count hg hi
  have hc := (register (B := B) (I := S.data n) h.cfg.count).assign 8 e.count
  have hs := hc.seq hv
  exact ⟨_,hs,ha,hd⟩

end DSA.RAM.Exact
