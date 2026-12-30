/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMDigits

@[expose] public section

namespace DSA.RAM.Exact

/-! The zeroth row is empty. Successive rows record active jobs
in at most K slots. Slot numbers may change. Zero denotes a vacancy
and a positive label is the original job index plus one. Only the
labels and heights are inputs, never the addresses. -/

structure Rows where
  K : ℕ
  N : ℕ
  id : ℕ → ℕ → ℕ
  ht : ℕ → ℕ → ℕ

namespace Rows

variable {n : ℕ} (R : Rows)

def At (i : Fin n) (r j : ℕ) := j < R.K ∧ R.id r j = i.val+1
def Here (i : Fin n) (r : ℕ) := ∃ j, R.At i r j

structure Layout (X : Instance (Fin n)) (h : Fin n → ℕ) : Prop where
  bounded : X.peak ≤ R.K
  integral : X.Integral h
  empty : ∀ j < R.K, R.id 0 j = 0
  lookup : ∀ r ≤ R.N, ∀ j < R.K, R.id r j ≠ 0 → ∃ i : Fin n, R.At i r j
  size : ∀ r ≤ R.N, ∀ (i : Fin n) j, R.At i r j → R.ht r j = h i
  unique : ∀ r ≤ R.N, ∀ (i : Fin n) j k, R.At i r j → R.At i r k → j = k
  cover : ∀ i : Fin n, ∃ r ≤ R.N, R.Here i r
  consecutive : ∀ i : Fin n, ∀ a b c, a ≤ b → b ≤ c → c ≤ R.N →
    R.Here i a → R.Here i c → R.Here i b
  meetings : ∀ i j, X.Meet i j ↔ ∃ r ≤ R.N, R.Here i r ∧ R.Here j r

/-- Local comparison across the cut between rows r and r+1. -/
def Pair (r p q j k : ℕ) : Prop :=
  R.id (r+1) j ≠ 0 →
    digit R.K q j + R.ht (r+1) j ≤ cap R.K q ∧
    (R.id r k = R.id (r+1) j → digit R.K p k = digit R.K q j) ∧
    (R.id (r+1) k ≠ 0 → j ≠ k →
      digit R.K q j + R.ht (r+1) j ≤ digit R.K q k ∨
      digit R.K q k + R.ht (r+1) k ≤ digit R.K q j)

def Step (r p q : ℕ) :=
  cap R.K p ≤ cap R.K q ∧ ∀ j < R.K, ∀ k < R.K, R.Pair r p q j k

inductive Reach : ℕ → ℕ → Prop where
  | start : Reach 0 0
  | next {r p q : ℕ} (prev : Reach r p) (small : q < states R.K)
      (step : R.Step r p q) : Reach (r+1) q

variable {R : Rows} {X : Instance (Fin n)} {h : Fin n → ℕ}
    {r p q j k : ℕ} {i i' : Fin n}

theorem At.ne (u : R.At i r j) : R.id r j ≠ 0 := by rw [u.2]; omega

theorem At.inj (u : R.At i r j) (v : R.At i' r j) : i = i' :=
  Fin.ext (Nat.succ.inj (u.2.symm.trans v.2))

theorem Layout.pos (H : R.Layout X h) (e : R.Here i r) : 0 < r := by
  obtain ⟨j,hj⟩ := e
  exact Nat.pos_of_ne_zero (fun he => hj.ne (he ▸ H.empty j hj.1))

theorem Reach.lt (u : R.Reach r q) : q < states R.K := by
  cases u with
  | start => exact states_pos _
  | next _ h _ => exact h

theorem Reach.succ : R.Reach (r+1) q ↔
    q < states R.K ∧ ∃ p, R.Reach r p ∧ R.Step r p q := by
  constructor
  · intro h
    cases h with
    | next h u v => exact ⟨u,_,h,v⟩
  · rintro ⟨u,p,h,v⟩
    exact .next h u v

/-- For each nonzero memory entry, a predecessor plus one. The
root stores a single positive marker in column zero. -/
def Saved (R : Rows) (r q value : ℕ) :=
  (value ≠ 0 ↔ R.Reach r q) ∧ (value ≠ 0 → 0 < r →
    R.Reach (r-1) (value-1) ∧ R.Step (r-1) (value-1) q)

def Trace (R : Rows) (qs : ℕ → ℕ) : Prop :=
  qs 0 = 0 ∧ ∀ r < R.N, R.Step r (qs r) (qs (r+1))

theorem Trace.cap_le {qs : ℕ → ℕ} (u : R.Trace qs) (hr : r ≤ R.N) :
    cap R.K (qs r) ≤ cap R.K (qs R.N) := by
  induction hr using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ r hr ih => exact (u.2 r hr).1.trans ih

end Rows

end DSA.RAM.Exact
