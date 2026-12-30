/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMLevel

@[expose] public section

namespace DSA.RAM.Peak
open Exact

open Exact.Term DSA.Parameters
open scoped DSA.RAM.Block

variable {B n D P j : ℕ} {e : Events n} {h : Fin n → ℕ}
    {m t : Mem} {i : Fin n}

def startGrid := set (.lit 9) (.lit 1) ▷ set (.lit 10) (.lit 1) ▷ set (.lit 11) degree
def compute := startGrid ▷ scan 8 levels level
def screen := branch .lessEqual (height * threshold) (reg 0) (zero 11) compute

def roundingCost (D : ℕ) := 3+(1+(classes D*(4+1+1)+1))
def screenCost (D : ℕ) := 1+roundingCost D

theorem init_run (u : Limits D B h) (m : Mem) (e : Events n) :
    ∃ t, Runs B (source e h D) startGrid m t 3 ∧ Keep 9 m t ∧ Powers D 0 t ∧ t 11 = D := by
  let I := source e h D
  let v := write m 9 1
  let w := write v 10 1
  have ha := (lit (m := m) (I := I) 1).assign 9 u.one
  have hb := (lit (m := v) (I := I) 1).assign 10 u.one
  have hc := (degree_term (m := w) (e := e) (h := h) (a := header D)).assign 11 u.room.degree
  have hg := ha.seq (hb.seq hc)
  refine ⟨_,hg,((Keep.write (l := 9) m 9 1).update 10 1).update 11 D,?_,write_eq ..⟩
  constructor <;> simp [v,w,write]

theorem compute_run (u : Limits D B h) (hp : 0 < P) (c : Job P i m) :
    ∃ t, Runs B (source e h D) compute m t (roundingCost D) ∧ Keep 8 m t ∧
      t 11 = proposal D P (h i) (classes D) := by
  obtain ⟨v,hv,hu,ha,hh⟩ := init_run u m e
  let A (j : ℕ) (t : Mem) := Keep 8 m t ∧ t 8 = j ∧ Powers D j t ∧
    t 11 = proposal D P (h i) j
  have hi : A 0 (write v 8 0) := by
    refine ⟨(hu.mono (k := 8)).update _ _,write_eq ..,?_,by simp [write,hh,proposal_zero]⟩
    exact ⟨by simp [write,ha.den],by simp [write,ha.num]⟩
  have hb (j : ℕ) (_ : j ≤ classes D) (t : Mem) (ht : A j t) :
      t 8 = j ∧ Term B (source e h D) t levels (classes D) := ⟨ht.2.1,levels_term⟩
  have hg (j : ℕ) (hj : j < classes D) (t : Mem) (ht : A j t) :
      ∃ w, Runs B (source e h D) level t w 4 ∧ w 8 = j ∧ A (j+1) (write w 8 (j+1)) := by
    obtain ⟨l,hl,hk,he⟩ := refresh_run (e := e) u hp (c.stable ht.1) ht.2.2.1 hj ht.2.2.2
    have hc : Powers D j l :=
      ⟨(hk.before _ (by decide)).trans ht.2.2.1.den,
        (hk.before _ (by decide)).trans ht.2.2.1.num⟩
    obtain ⟨w,hw,hn,hs,hy⟩ := increase_run (e := e) u hj hc
    have hu' := (hk.mono (k := 9)).trans hn
    have hrun := hl.seq hw
    refine ⟨w,hrun,(hu'.before _ (by decide)).trans ht.2.1,
      (ht.1.trans hu'.mono).update _ _,write_eq ..,?_,by simp [write,hy,he]⟩
    exact ⟨by simp [write,hs.den],by simp [write,hs.num]⟩
  obtain ⟨w,hw,hk,_,_,he⟩ := scanning A hb u.room.levels hg hi
  have hf := hv.seq hw
  exact ⟨_,hf,hk,he⟩

theorem screen_run (u : Limits D B h) (hp : 0 < P) (c : Job P i m) :
    ∃ t, Runs B (source e h D) screen m t (screenCost D) ∧ Keep 8 m t ∧
      t 11 = code D P (h i) := by
  have hx : Term B (source e h D) m height (h i) := height_term c.index i.isLt
  have hh := (hx.mul threshold_term).le (register c.peak)
  unfold screen code
  split
  · rename_i ht
    have hv := hh.use (c := zero 11) (d := compute) ht ((lit 0).assign 11 (Nat.zero_le B))
    exact ⟨_,hv.weaken (by unfold screenCost roundingCost;omega),Keep.write _ 11 _,write_eq ..⟩
  rename_i ht
  obtain ⟨t,hv,hk,he⟩ := compute_run (e := e) u hp c
  have hg := hh.miss (c := zero 11) ht hv
  exact ⟨_,hg,hk,he⟩

theorem code_le (u : Limits D B h) (P x : ℕ) : code D P x ≤ B := by
  unfold code
  split
  · exact Nat.zero_le _
  exact (proposal_le u.large le_rfl).trans u.powers

end DSA.RAM.Peak
