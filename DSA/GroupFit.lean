/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupScale
public import DSA.ExactRAMTerm

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}

/-- Memory cells 0,1,2,3 hold the scaled capacity, current row count,
candidate height and search cursor. In the row array the cell after
the last open row is always zero. The first fitting index is therefore
also correct when the request opens a fresh row. -/
def loc (column i : ℕ) := 128+32*i+column
def addr (column : ℕ) (i : E) := E.lit 128 + E.lit 32*i + E.lit column
def atRow (i : E) := E.get (addr 0 i)

theorem at_loc {e : E} (h : Term B I m e i) (j : ℕ) :
    Term B I m (addr j e) (loc j i) :=
  ((lit 128).add ((lit 32).mul h)).add (lit j)

structure Ledger (s : ℕ) (τ : ℚ) (t : Table ι) (m : Mem) : Prop where
  cap : Code s (τ^18) (m 0)
  count : m 1 = t.count
  used : ∀ j ≤ t.count, Code s (t.used j) (m (loc 0 j))
  spare : t.used t.count = 0

theorem Table.next_spec (h : t.used t.count = 0) (hz : z ≤ τ^18) :
    let j := t.next (τ^18) z
    j ≤ t.count ∧ t.used j + z ≤ τ^18 ∧ ∀ i < j, τ^18 < t.used i + z := by
  let test (j : ℕ) := decide (t.used j + z ≤ τ^18)
  cases he : (List.range t.count).find? test with
  | none =>
    have he' : t.next (τ^18) z = t.count := by unfold Table.next;rw [he];rfl
    rw [he']
    refine ⟨le_rfl,by rw [h,zero_add];exact hz,?_⟩
    intro i hi
    have := List.find?_eq_none.mp he i (List.mem_range.mpr hi)
    simpa [test] using this
  | some j =>
    have he' : t.next (τ^18) z = j := by unfold Table.next;rw [he];rfl
    rw [he']
    obtain ⟨hj,k,hk,hkj,hlt⟩ := List.find?_eq_some_iff_getElem.mp he
    rw [List.getElem_range] at hkj
    subst k
    refine ⟨(List.mem_range.mp (List.mem_of_find?_eq_some he)).le,of_decide_eq_true hj,?_⟩
    exact fun i hi => by simpa [test] using hlt i hi

def firstFit := zero 3 ▷ loop (reg 0) (atRow (reg 3)+reg 2) (inc 3)

theorem firstFit_spec (I : Words) (h : Ledger s τ t m)
    (hu : Code s z (m 2)) (hs : 0 < s) (hz : z ≤ τ^18) (hb : t.count ≤ B) :
    Runs B I firstFit m (write m 3 (t.next (τ^18) z)) (2*t.count+2) := by
  let p := t.next (τ^18) z
  obtain ⟨hp,hfit,hlt⟩ := Table.next_spec h.spare hz
  let R (i : ℕ) (u : Mem) := u = write m 3 i
  have test (i : ℕ) (hi : i ≤ p) (u : Mem) (hr : R i u) :
      E.safe B I u (reg 0) ∧ E.safe B I u (atRow (reg 3)+reg 2) ∧
        ((reg 0).val I u < (atRow (reg 3)+reg 2).val I u ↔ i < p) := by
    change u = _ at hr
    subst u
    have hx : Term B I (write m 3 i) (reg 3) i := register (write_eq ..)
    have hh := ((at_loc hx 0).get (write_ne (by unfold loc;omega : loc 0 i ≠ 3) m i)).add
      (register (write_ne (by decide : 2 ≠ 3) m i))
    have hc : Term B I (write m 3 i) (reg 0) (m 0) := register (write_ne (by decide) m i)
    refine ⟨hc.1,hh.1,?_⟩
    rw [atRow,hc.2,hh.2,h.cap.lt ((h.used i (hi.trans hp)).add hu) hs]
    exact ⟨fun hgt => hi.lt_of_ne (by intro e; subst i; exact hgt.not_ge hfit),hlt i⟩
  have body (i : ℕ) (hi : i < p) (u : Mem) (hr : R i u) :
      ∃ v, Runs B I (inc 3) u v 1 ∧ R (i+1) v := by
    change u = _ at hr
    subst u
    exact ⟨_,bump (write_eq ..) (hi.trans_le (hp.trans hb)),Function.update_idem ..⟩
  obtain ⟨u,he,hr⟩ := Runs.iterate _ _ R test body rfl
  change u = _ at hr
  subst u
  refine (((lit 0).assign 3 (Nat.zero_le B)).seq he).weaken ?_
  unfold p
  omega

end DSA.RAM.Grouping
