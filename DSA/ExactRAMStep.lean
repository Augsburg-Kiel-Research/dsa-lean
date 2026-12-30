/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMPair

@[expose] public section

namespace DSA.RAM.Exact

open Term
open scoped DSA.RAM.Block

variable {B n r p q : ℕ} {R : Rows} {m t : Mem} {I : Words}

def outer := scan 12 (reg 0) inner
def outerCost (K : ℕ) := 1+(K*(innerCost K+1+1)+1)

theorem Control.outer (h : Control B R n r p q m) :
    ∃ t, Runs B I Exact.outer m t (outerCost R.K) ∧ Keep 11 m t ∧
      (t 11 ≠ 0 ↔ m 11 ≠ 0 ∧ ∀ j < R.K, ∀ k < R.K, R.Pair r p q j k) := by
  let A (j : ℕ) (t : Mem) := Keep 11 m t ∧ t 12 = j ∧
      (t 11 ≠ 0 ↔ m 11 ≠ 0 ∧ ∀ l < j, ∀ k < R.K, R.Pair r p q l k)
  have hi : A 0 (write m 12 0) := by
    refine ⟨Keep.write _ 12 0,write_eq ..,?_⟩
    simp [write]
  have hb (j : ℕ) (_ : j ≤ R.K) (t : Mem) (ht : A j t) :
      t 12 = j ∧ Term B I t (reg 0) R.K :=
    ⟨ht.2.1,register (h.stable ht.1).env.count⟩
  have hg (j : ℕ) (hj : j < R.K) (t : Mem) (ht : A j t) :
      ∃ v, Runs B I Exact.inner t v (innerCost R.K) ∧ v 12 = j ∧ A (j+1) (write v 12 (j+1)) := by
    obtain ⟨v,hv,hu,ev,he⟩ := (h.stable ht.1).inner (I := I) hj ht.2.1
    refine ⟨v,hv,ev,(ht.1.trans hu).update _ _,write_eq ..,?_⟩
    rw [write_ne (by decide : 11 ≠ 12),he,ht.2.2,Nat.forall_lt_succ_right,and_assoc]
  obtain ⟨u,hu,ha,_,hf⟩ := scanning A hb h.cap.count hg hi
  exact ⟨_,hu,ha,hf⟩

def ready : Guard :=
  conjunction (negate (branch .equal (.get (index (reg 7) (reg 10))) (.lit 0)))
    (branch .lessEqual (topAt (reg 10)) (topAt (reg 8)))

def initFlag := ready (set (.lit 11) (.lit 1)) (zero 11)
def verify := initFlag ▷ outer
def verifyCost (K : ℕ) := 3+outerCost K

def Enabled (R : Rows) (r p q : ℕ) := R.Reach r p ∧ R.Step r p q

theorem Control.ready (h : Control B R n r p q m) (hs : R.Saved r p (m (cell R r p))) :
    Checks B I m Exact.ready (R.Reach r p ∧ Exact.cap R.K p ≤ Exact.cap R.K q) 2 := by
  have hr := register (B := B) (I := I) h.row
  have hp := register (B := B) (I := I) h.prev
  have hq := register (B := B) (I := I) h.new
  have ho := ((hr.index_term hp h.env.toConfig).get rfl).equal (lit 0)
  have hc := (hp.cap_term h.env.toConfig).le (hq.cap_term h.env.toConfig)
  unfold Exact.ready
  have hf := (ho.not.congr hs.1).and hc
  exact hf

theorem Control.flag (h : Control B R n r p q m) (hs : R.Saved r p (m (cell R r p))) :
    ∃ t, Runs B I initFlag m t 3 ∧ Keep 11 m t ∧
      (t 11 ≠ 0 ↔ R.Reach r p ∧ Exact.cap R.K p ≤ Exact.cap R.K q) := by
  have hh := h.ready (I := I) hs
  unfold initFlag
  by_cases hv : R.Reach r p ∧ Exact.cap R.K p ≤ Exact.cap R.K q
  · have hh1 := hh.use (d := zero 11) hv ((lit 1).assign 11 h.cap.one)
    exact ⟨_,hh1,Keep.write _ 11 1,by simp [write_eq,hv]⟩
  · have hh2 := hh.miss (c := set (.lit 11) (.lit 1)) (d := zero 11) hv
      ((lit 0).assign 11 (Nat.zero_le B))
    exact ⟨_,hh2,Keep.write _ 11 0,by simp [write_eq,hv]⟩

theorem Control.enabled (h : Control B R n r p q m) (hs : R.Saved r p (m (cell R r p))) :
    ∃ u, Runs B I Exact.verify m u (verifyCost R.K) ∧ Keep 11 m u ∧
      (u 11 ≠ 0 ↔ Enabled R r p q) := by
  obtain ⟨t,ht,hu,he⟩ := h.flag (I := I) hs
  obtain ⟨u,hv,hw,hg⟩ := (h.stable hu).outer (I := I)
  exact ⟨u,ht.seq hv,hu.trans hw,by rw [hg,he,and_assoc];rfl⟩

def record := branch .equal (reg 11) (.lit 0) .skip (set (.lit 9) (reg 10 + E.lit 1))
def tryOld := verify ▷ record
def tryCost (K : ℕ) := verifyCost K + 2

def Candidates (R : Rows) (r q endAt value : ℕ) :=
  (value ≠ 0 ↔ ∃ p < endAt, Enabled R r p q) ∧
  (value ≠ 0 → Enabled R r (value-1) q)

theorem Control.extend (h : Control B R n r p q m) (hs : R.Saved r p (m (cell R r p)))
    (ht : p < states R.K) (hc : Candidates R r q p (m 9)) :
    ∃ u, Runs B I tryOld m u (tryCost R.K) ∧ Keep 9 m u ∧ u 10 = p ∧
      Candidates R r q (p+1) (u 9) := by
  obtain ⟨t,hu,hv,he⟩ := h.enabled (I := I) hs
  have hz := (register (B := B) (I := I) (rfl : t 11 = t 11)).equal (lit 0)
  have hp := (hv.before 10 (by decide)).trans h.prev
  have ha := ((register (B := B) (I := I) hp).add (lit 1)).assign 9 (ht.trans_le h.cap.room)
  have hw : Keep 9 m t := hv.mono
  unfold tryOld record
  by_cases hb : t 11 = 0
  · have hg := hz.use (d := set (.lit 9) (reg 10 + E.lit 1)) hb
      ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    refine ⟨t,hu.seq hg,hw,hp,?_⟩
    rw [hv.before 9 (by decide)]
    refine ⟨hc.1.trans ?_,hc.2⟩
    constructor
    · rintro ⟨z,hz,hg⟩
      exact ⟨z,by omega,hg⟩
    rintro ⟨z,hz,hg⟩
    have hh : z ≠ p := by rintro rfl;exact he.mpr hg hb
    exact ⟨z,by omega,hg⟩
  · have hg := hz.miss (c := .skip) hb ha
    refine ⟨_,hu.seq hg,hw.update _ _,?_,?_⟩
    · simp [write,hp]
    rw [write_eq]
    exact ⟨⟨fun _ => ⟨p,by omega,he.mp hb⟩,fun _ => by omega⟩,fun _ => he.mp hb⟩

end DSA.RAM.Exact
