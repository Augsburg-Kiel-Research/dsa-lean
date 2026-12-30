/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMOrderSort

@[expose] public section

namespace DSA.RAM.Peak.Order
open Exact Exact.Term Block
open scoped DSA.RAM.Block

/-! The selected program writes its entire downstream input vector,
including the header. The memory slices for the permutation and the
printer are disjoint. -/

variable {n B i k w N : ℕ} {S : Sheet n} {m : Mem} {a : Header}
    {e : Events n} {I : Words} {c : Cmd}

def Config (a : Header) (m : Mem) := m 12 = a.D ∧ m 13 = a.tiny ∧ m 14 = a.levels
def Bounded (a : Header) (B : ℕ) := a.D ≤ B ∧ a.tiny ≤ B ∧ a.levels ≤ B

structure Readable (e : Events n) (a : Header) (i : ℕ) (m : Mem) : Prop where
  current : m 7 = i
  config : Config a m
  sorted : Permuted e m

def eventAt (j : E) := E.get (address + amount + j)
def jobAt (j : E) := eventAt j % jobs
def ended (j : E) := eventAt j / jobs
def begun (j : E) := E.lit 1 - ended j

theorem fields {j : ℕ} {x : E} (h : Readable e a i m)
    (ht : Term B S.data m x j) (hj : j < 2*n) :
    let y := e ⟨j,hj⟩
    Term B S.data m (jobAt x) y.1.val ∧
    Term B S.data m (heightAt (jobAt x)) (S.h y.1) ∧
    Term B S.data m (ended x) (if y.2 then 0 else 1) ∧
    Term B S.data m (begun x) (if y.2 then 1 else 0) := by
  let y := e ⟨j,hj⟩
  have hp : 0 < n := by omega
  have he := ((address_term.add amount_term).add ht).get (h.sorted _ hj)
  have h₁ := (he.mod jobs_term hp).eq (Sheet.mod_div _).1
  have h₂ := (he.div jobs_term hp).eq (Sheet.mod_div _).2
  exact ⟨h₁,height_term h₁ y.1.isLt,h₂,((lit 1).sub h₂ (by split <;> decide)).eq
    (by split <;> rfl)⟩

def storeAt (x : E) := set (adr (reg 7 + E.lit 1)) x
def Writes (B : ℕ) (I : Words) (m : Mem) (i k : ℕ) (c : Cmd) (w : ℕ) :=
  Runs B I c m (write m (bottom (i+1)) k) w

theorem write_value {x : E} (hi : m 7 = i) (h : Term B I m x k) (hk : k ≤ B)
    (hw : 1 ≤ w := by decide) (hx : Fit x := by decide) : Writes B I m i k (storeAt x) w :=
  (((register hi).add (lit 1)).bottom_term.save h hk (by decide) hx).weaken hw

def Fills (B : ℕ) (S : Sheet n) (e : Events n) (a : Header) (y : Fin N → ℕ)
    (c : Cmd) (w : ℕ) := ∀ i (hi : i < N) (m : Mem), Readable e a i m →
      Writes B S.data m i (y ⟨i,hi⟩) c w

def prepare (x : E) (c : Cmd) := set (.lit 2) x ▷ scan 7 (reg 2) c
def prepCost (N w : ℕ) := 1 + (1+(N*(w+1+1)+1))

structure Preparing (e : Events n) (a : Header) (y : Fin N → ℕ) (i : ℕ) (m : Mem) : Prop where
  ready : Readable e a i m
  length : m 2 = N
  first : ∀ j : Fin N, j.val < i → m (bottom (j.val+1)) = y j

theorem prepare_run {x : E} {y : Fin N → ℕ} (h : Fills B S e a y c w)
    (he : Permuted e m) (ha : Config a m) (hx : Term B S.data m x N)
    (hn : N ≤ 6*n+5) (hv : N ≤ B) (hf : Fit x := by decide) :
    ∃ t, Runs B S.data (prepare x c) m t (prepCost N w) ∧ Holds y t ∧ t 2 = N := by
  have init : Preparing e a y 0 (write (write m 2 N) 7 0) := by
    refine ⟨⟨write_eq ..,?_,?_⟩,by simp [write],fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    · simpa [Config,write] using ha
    intro i hi
    rw [write_ne (by omega),write_ne (by omega),he _ hi]
  have step (i : ℕ) (hi : i < N) (u : Mem) (hu : Preparing e a y i u) :
      ∃ t, Runs B S.data c u t w ∧ t 7 = i ∧ Preparing e a y (i+1) (write t 7 (i+1)) := by
    have hc := hu.ready.config
    refine ⟨_,h _ hi _ hu.ready,(write_ne (by unfold bottom;omega) _ _).trans hu.ready.current,
      ⟨write_eq ..,?_,?_⟩,?_,?_⟩
    · unfold Config at *
      rw [write_ne (by decide),write_ne (by unfold bottom;omega),
        write_ne (by decide),write_ne (by unfold bottom;omega),
        write_ne (by decide),write_ne (by unfold bottom;omega)]
      exact hc
    · intro j hj
      rw [write_ne (by omega),write_ne (by unfold bottom;omega),hu.ready.sorted _ hj]
    · rw [write_ne (by decide),write_ne (by unfold bottom;omega),hu.length]
    intro j hj
    rw [write_ne (by unfold bottom;omega)]
    by_cases hji : j.val = i
    · subst i;rw [write_eq]
    rw [write_ne (by unfold bottom;omega),hu.first _ (by omega)]
  obtain ⟨t,ht,hu⟩ := scanning (b := reg 2) (Preparing e a y)
    (fun _ _ _ hh => ⟨hh.ready.current,register hh.length⟩) hv step init
  exact ⟨t,(hx.assign 2 hv hf).seq ht,fun j => hu.first j j.isLt,hu.length⟩

end DSA.RAM.Peak.Order
