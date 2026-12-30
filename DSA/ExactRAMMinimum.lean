/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMForward

@[expose] public section

namespace DSA.RAM.Exact

/-! The capacity is the high digit. Thus a linear search for
the first marked state in the final row gives a minimum height.
Existence follows from the integer coloring and flooring argument. -/

open Term
open scoped DSA.RAM.Block

variable {B n r q : ℕ} {R : Rows} {m t : Mem} {I : Words}
  {X : Instance (Fin n)} {h : Fin n → ℕ}

def status := E.get (index (reg 1) (reg 8))
def minimum := zero 8 ▷ loop status (.lit 1) (inc 8)
def minCost (K : ℕ) := 1+(states K*(1+1)+1)

theorem minimum_run (e : Enough B R n) (c : Env R n m) (hf : Filled R m R.N)
    (H : R.Layout X h) :
    ∃ t, Runs B I minimum m t (minCost R.K) ∧ Env R n t ∧ Filled R t R.N ∧
      R.Reach R.N (t 8) ∧ ∀ p, R.Reach R.N p → t 8 ≤ p := by
  classical
  have ha : ∃ q, R.Reach R.N q := by
    obtain ⟨q,hq,_⟩ := H.complete
    exact ⟨q,hq⟩
  let q := Nat.find ha
  have hq : R.Reach R.N q := Nat.find_spec ha
  have hp (p : ℕ) (u : R.Reach R.N p) : q ≤ p := Nat.find_min' ha u
  let A (p : ℕ) (t : Mem) := Keep 8 m t ∧ t 8 = p
  have hh : A 0 (write m 8 0) := ⟨Keep.write m 8 0,write_eq ..⟩
  have hb (p : ℕ) (h : p ≤ q) (t : Mem) (ht : A p t) :
      status.safe B I t ∧ E.safe B I t (.lit 1) ∧
        (status.val I t < E.val I t (.lit 1) ↔ p < q) := by
    have hc := c.stable ht.1
    have hu := (hf.stable ht.1 _ le_rfl _ (h.trans_lt hq.lt)).1
    have hg := ((register (B := B) (I := I) hc.rows).index_term
      (register ht.2) hc.toConfig).get rfl
    refine ⟨hg.1,trivial,?_⟩
    change (E.get (index (reg 1) (reg 8))).val I t < 1 ↔ _
    rw [hg.2]
    by_cases hz : t (cell R R.N p) = 0
    · have hne : p ≠ q := by rintro rfl; exact hu.mpr hq hz
      omega
    · have := hp _ (hu.mp hz)
      omega
  have hg (p : ℕ) (h : p < q) (t : Mem) (ht : A p t) :
      ∃ u, Runs B I (inc 8) t u 1 ∧ A (p+1) u :=
    ⟨_,bump ht.2 ((h.trans hq.lt).trans_le e.room),ht.1.update _ _,write_eq ..⟩
  obtain ⟨v,hv,hu,he⟩ := Runs.iterate status (.lit 1) A hb hg hh
  have hz := (lit (B := B) (I := I) (m := m) 0).assign 8 (Nat.zero_le _)
  refine ⟨v,(hz.seq hv).weaken ?_,c.stable hu,hf.stable hu,he ▸ hq,he ▸ hp⟩
  have := hq.lt
  unfold minCost
  omega

variable {T : ℕ → ℕ → ℕ} {qs : ℕ → ℕ} {y : Fin n → ℕ}

structure Replay (R : Rows) (T : ℕ → ℕ → ℕ) (qs : ℕ → ℕ) (y : Fin n → ℕ) : Prop where
  links : R.Links T qs R.N
  decode : ∀ r ≤ R.N, R.Encodes y r (qs r)

def Stored (R : Rows) (T : ℕ → ℕ → ℕ) (m : Mem) :=
  ∀ r ≤ R.N, ∀ q < states R.K, m (cell R r q) = T r q

theorem Stored.stable {l : ℕ} (h : Stored R T m) (g : Keep l m t) : Stored R T t := by
  intro r hr q hq
  rw [g.after _ (by unfold cell;omega),h _ hr _ hq]

end DSA.RAM.Exact
