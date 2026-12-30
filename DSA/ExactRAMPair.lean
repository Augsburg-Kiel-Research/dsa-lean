/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMLayout

@[expose] public section

namespace DSA.RAM.Exact

open Term
set_option maxRecDepth 8192
open scoped DSA.RAM.Block

/-! The double loop charges a bounded comparison for each ordered
pair of active slots. Register eleven is a rejection flag. Once
cleared it is never set during the loop. -/

variable {B n r p q j k : ℕ} {R : Rows} {m t : Mem} {I : Words}

structure Control (B : ℕ) (R : Rows) (n r p q : ℕ) (m : Mem) : Prop where
  env : Env R n m
  cap : Enough B R n
  next : r < R.N
  row : m 7 = r
  new : m 8 = q
  prev : m 10 = p

theorem Control.stable (h : Control B R n r p q m) (g : Keep 11 m t) :
    Control B R n r p q t :=
  ⟨h.env.stable g,h.cap,h.next,(g.before _ (by decide)).trans h.row,
    (g.before _ (by decide)).trans h.new,(g.before _ (by decide)).trans h.prev⟩

def goodPair : Guard :=
  let r := reg 7
  let s := r + E.lit 1
  let j := reg 12
  let k := reg 13
  let a := digitAt (reg 8) j
  let b := digitAt (reg 8) k
  let x := a + ht s j
  let y := b + ht s k
  implication (negate (branch .equal (tag s j) (.lit 0)))
    (conjunction (branch .lessEqual x (topAt (reg 8)))
      (conjunction (implication (branch .equal (tag r k) (tag s j))
        (branch .equal (digitAt (reg 10) k) a))
      (implication (negate (branch .equal (tag s k) (.lit 0)))
        (implication (negate (branch .equal j k))
          (disjunction (branch .lessEqual x b) (branch .lessEqual y a))))))

set_option maxHeartbeats 600000 in
theorem Control.pair (h : Control B R n r p q m)
    (hj : j < R.K) (hk : k < R.K) (ej : m 12 = j) (ek : m 13 = k) :
    Checks B I m goodPair (R.Pair r p q j k) 8 := by
  have hr := register (B := B) (I := I) h.row
  have hs := hr.add (lit 1)
  have hu := register (B := B) (I := I) ej
  have hv := register (B := B) (I := I) ek
  have hq := register (B := B) (I := I) h.new
  have hp := register (B := B) (I := I) h.prev
  have ha := hq.digit_term hu h.env.toConfig h.cap hj
  have hb := hq.digit_term hv h.env.toConfig h.cap hk
  have hx := ha.add (hs.ht_term hu h.env h.next hj)
  have hy := hb.add (hs.ht_term hv h.env h.next hk)
  have hi := hs.id_term hu h.env h.next hj
  have hl := hs.id_term hv h.env h.next hk
  have ho := hr.id_term hv h.env h.next.le hk
  have hc := ((hi.equal (lit 0)).not).imp ((hx.le (hq.cap_term h.env.toConfig)).and
    (((ho.equal hi).imp ((hp.digit_term hv h.env.toConfig h.cap hk).equal ha)).and
    ((hl.equal (lit 0)).not.imp ((hu.equal hv).not.imp ((hx.le hb).or (hy.le ha))))))
  unfold goodPair Rows.Pair
  exact hc

def verifyPair : Cmd := goodPair .skip (zero 11)

theorem Control.verify (h : Control B R n r p q m)
    (hj : j < R.K) (hk : k < R.K) (ej : m 12 = j) (ek : m 13 = k) :
    ∃ t, Runs B I verifyPair m t 9 ∧ Keep 11 m t ∧ t 12 = j ∧ t 13 = k ∧
      (t 11 ≠ 0 ↔ m 11 ≠ 0 ∧ R.Pair r p q j k) := by
  have hh := h.pair (I := I) hj hk ej ek
  unfold verifyPair
  by_cases hv : R.Pair r p q j k
  · have hh1 := hh.use (d := zero 11) hv ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    exact ⟨m,hh1,Keep.refl ..,
      ej,ek,by simp [hv]⟩
  · have hh2 := hh.miss (c := .skip) (d := zero 11) hv ((lit 0).assign 11 (Nat.zero_le B))
    exact ⟨_,hh2,Keep.write _ 11 0,
      (write_ne (by decide : 12 ≠ 11) _ _).trans ej,
      (write_ne (by decide : 13 ≠ 11) _ _).trans ek,by simp [write_eq,hv]⟩

def inner := scan 13 (reg 0) verifyPair
def innerCost (K : ℕ) := 1+(K*(9+1+1)+1)

theorem Control.inner (h : Control B R n r p q m) (hj : j < R.K) (ej : m 12 = j) :
    ∃ t, Runs B I Exact.inner m t (innerCost R.K) ∧ Keep 11 m t ∧ t 12 = j ∧
      (t 11 ≠ 0 ↔ m 11 ≠ 0 ∧ ∀ k < R.K, R.Pair r p q j k) := by
  let A (k : ℕ) (t : Mem) := Keep 11 m t ∧ t 12 = j ∧ t 13 = k ∧
      (t 11 ≠ 0 ↔ m 11 ≠ 0 ∧ ∀ l < k, R.Pair r p q j l)
  have hi : A 0 (write m 13 0) := by
    refine ⟨Keep.write _ 13 0,?_,write_eq ..,?_⟩ <;> simp [write,ej]
  have hb (k : ℕ) (_ : k ≤ R.K) (t : Mem) (ht : A k t) :
      t 13 = k ∧ Term B I t (reg 0) R.K :=
    ⟨ht.2.2.1,register (h.stable ht.1).env.count⟩
  have hg (k : ℕ) (hk : k < R.K) (t : Mem) (ht : A k t) :
      ∃ v, Runs B I verifyPair t v 9 ∧ v 13 = k ∧ A (k+1) (write v 13 (k+1)) := by
    obtain ⟨v,hv,hu,ev,ek,he⟩ := (h.stable ht.1).verify (I := I) hj hk ht.2.1 ht.2.2.1
    refine ⟨v,hv,ek,(ht.1.trans hu).update _ _,?_,write_eq ..,?_⟩
    · simp [write,ev]
    · rw [write_ne (by decide : 11 ≠ 13),he,ht.2.2.2,Nat.forall_lt_succ_right,and_assoc]
  obtain ⟨u,hu,ha,eh,_,hf⟩ := scanning A hb h.cap.count hg hi
  exact ⟨_,hu,ha,eh,hf⟩

end DSA.RAM.Exact
