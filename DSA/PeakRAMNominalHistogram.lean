/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalCount

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

variable {n b N i j B : ℕ} {F : Table n b N} {m s t : Mem} {I : Words}

def amount := E.lit 2 * reg 10
def clear := scan 65 amount (record 22 (.lit 0))
def clearCost (n : ℕ) := 1+(2*n*(1+1+1)+1)

def HasCounts (m : Mem) (n : ℕ) (g : ℕ → ℕ) := ∀ j < 2*n, m (loc 22 j) = g j

theorem clear_run (I : Words) (v : F.Room B) (h : Merged F m) :
    ∃ t, Runs B I clear m t (clearCost n) ∧ Merged F t ∧ HasCounts t n (fun _ => 0) := by
  let R (i : ℕ) (m : Mem) := m 65 = i ∧ Merged F m ∧ ∀ j < i, m (loc 22 j) = 0
  have init : R 0 (write m 65 0) := ⟨write_eq ..,h.reg _ (.inl rfl),
    fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  have hg (i : ℕ) (_ : i < 2*n) (s : Mem) (a : R i s) :
      ∃ t, Runs B I (record 22 (.lit 0)) s t 1 ∧ t 65 = i ∧ R (i+1) (write t 65 (i+1)) := by
    obtain ⟨he,hs,hz⟩ := a
    have hu := (at_loc (register (I := I) he) 22).save (lit 0) (Nat.zero_le B)
    refine ⟨_,hu,(write_ne (by unfold loc;omega) _ _).trans he,write_eq ..,
      (hs.update i 0).reg _ (.inl rfl),?_⟩
    intro j hj
    rw [write_ne (by unfold loc;omega)]
    by_cases hji : j = i
    · rw [hji,write_eq]
    rw [write_ne (by unfold loc;omega),hz _ (by omega)]
  obtain ⟨_,ht,_,hs,hc⟩ := scanning (b := amount) R
    (fun _ _ _ a => ⟨a.1,(lit 2).mul (register a.2.1.data.input.jobs)⟩)
    (Nat.le_of_succ_le v.count) hg init
  exact ⟨_,ht,hs,hc⟩

def addOne (e : E) := set (addr 22 e) (lookup 22 e + E.lit 1)
def addSeries (e : E) := scan 65 (reg 66) (addOne e)
def addCost (N : ℕ) := 1+(N*(1+1+1)+1)

theorem tally_run (I : Words) {e : E} (v : F.Room B) (h : Merged F m)
    (g : ℕ → ℕ) (hg : ∀ j, g j ≤ N) (hm : HasCounts m n g)
    (f : Fin N → ℕ) (hf : ∀ k, f k < 2*n)
    (hr : ∀ (k : Fin N) (t : Mem), Merged F t → t 65 = k.val → Term B I t e (f k))
    (fa : Fit (addr 22 e) := by decide) (fb : Fit (lookup 22 e + E.lit 1) := by decide) :
    ∃ t, Runs B I (addSeries e) m t (addCost N) ∧ Merged F t ∧
      HasCounts t n (fun j => g j + tally f N j) := by
  let R (i : ℕ) (m : Mem) := m 65 = i ∧ Merged F m ∧ HasCounts m n (fun j => g j + tally f i j)
  have init : R 0 (write m 65 0) := by
    refine ⟨write_eq ..,h.reg _ (.inl rfl),?_⟩
    intro j hj
    dsimp only
    rw [write_ne (by unfold loc;omega),hm _ hj,tally_zero,add_zero]
  have step (i : ℕ) (hi : i < N) (s : Mem) (a : R i s) :
      ∃ t, Runs B I (addOne e) s t 1 ∧ t 65 = i ∧ R (i+1) (write t 65 (i+1)) := by
    obtain ⟨he,hs,hz⟩ := a
    let k : Fin N := ⟨i,hi⟩
    have ht := hr k s hs he
    have hv : g (f k) + tally f i (f k) + 1 ≤ B := by
      have := v.count
      have := v.size
      have := tally_le f i (f k)
      have := hg (f k)
      omega
    have hu := (at_loc ht 22).save ((readAt ht (hz (f k) (hf k))).add (lit 1)) hv fa fb
    refine ⟨_,hu,(write_ne (by unfold loc;omega) _ _).trans he,write_eq ..,
      (hs.update _ _).reg _ (.inl rfl),?_⟩
    intro j hj
    dsimp only
    rw [write_ne (by unfold loc;omega),tally_next _ hi]
    by_cases hjk : j = f k
    · rw [ite_eq_left hjk,hjk,write_eq,add_assoc]
    rw [write_ne (by unfold loc;omega),hz _ hj,ite_eq_right hjk,add_zero]
  obtain ⟨_,ht,_,hs,hc⟩ := scanning (b := reg 66) R
    (fun _ _ _ a => ⟨a.1,register a.2.1.data.count⟩) v.length step init
  exact ⟨_,ht,hs,hc⟩

def histogram := clear ▷ addSeries (lookup 19 (reg 65)) ▷ addSeries (lookup 20 (reg 65))
def histCost (n N : ℕ) := clearCost n + (addCost N+addCost N)

theorem hist_run (I : Words) (v : F.Room B) (h : Merged F m) :
    ∃ t, Runs B I histogram m t (histCost n N) ∧ Merged F t ∧
      HasCounts t n (fun j => tally F.left N j + tally F.right N j) := by
  obtain ⟨u,hu,hu',hz⟩ := clear_run I v h
  obtain ⟨r,hr,hr',hx⟩ := tally_run I (e := lookup 19 (reg 65)) v hu'
    _ (fun _ => Nat.zero_le _) hz F.left (fun k => (v.endpoints k).1)
    (fun k _ hh he => readAt (register he) (hh.row k).1)
  simp only [zero_add] at hx
  obtain ⟨t,ht,ht',hw⟩ := tally_run I (e := lookup 20 (reg 65)) v hr'
    (tally F.left N) (tally_le _ _) hx F.right (fun k => (v.endpoints k).2)
    (fun k _ hh he => readAt (register he) (hh.row k).2.1)
  exact ⟨t,hu.seq (hr.seq ht),ht',hw⟩

end DSA.RAM.Peak.Nominal
