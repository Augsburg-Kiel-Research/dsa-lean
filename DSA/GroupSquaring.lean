/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupReserve

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

open UnitHeap.Multi
variable {c : Cmd}

def square := set (.lit 131) (reg 131 * reg 131)

def raise : ℕ → Cmd
  | 0 => .skip
  | j+1 => raise j ▷ square

theorem raise_spec (I : Words) (h : m 131 = x) (hx : 0 < x)
    (hb : x^(2^k) ≤ B) :
    ∃ n, Runs B I (raise k) m n k ∧ n 131 = x^(2^k) ∧ ∀ j, j ≠ 131 → n j = m j := by
  induction k with
  | zero => exact ⟨_,Runs.skip _ I m,by simpa using h,fun _ _ => rfl⟩
  | succ k ih =>
    have he : x^(2^(k+1)) = x^(2^k)*x^(2^k) := by
      rw [pow_succ 2 k,pow_mul,sq]
    have hc : x^(2^k) ≤ B := by
      rw [he] at hb
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans hb
    obtain ⟨t,ht,hu,hv⟩ := ih hc
    have e := register (I := I) (B := B) hu
    have hw := ((e.mul e).eq he.symm).assign 131 hb
    exact ⟨_,ht.seq hw,write_eq ..,fun _ hj => (write_ne hj ..).trans (hv _ hj)⟩

def combineWidth :=
  set (.lit 131) (reg 96 + reg 8 + reg 10 + reg 64 + reg 9 + E.lit 2) ▷ raise 10

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 2048 in
theorem width_spec (I : Words) (r : Room D q) (h : Fields D m) (g : Reads D.a m n)
    (hq : m 64 = q) :
    ∃ t, Runs B I combineWidth n t 11 ∧ t 131 = width D q ∧ ∀ i, i ≠ 131 → t i = n i := by
  have ha := register (I := I) (B := B) ((g.reg 96 (by decide) (by decide)).trans h.base)
  have hs := register (I := I) (B := B) ((g.reg 8 (by decide) (by decide)).trans h.scale)
  have hn := register (I := I) (B := B) ((g.reg 10 (by decide) (by decide)).trans h.tags)
  have hu := register (I := I) (B := B) ((g.reg 64 (by decide) (by decide)).trans hq)
  have hh := register (I := I) (B := B) ((g.reg 9 (by decide) (by decide)).trans h.horizon)
  have he := (((((ha.add hs).add hn).add hu).add hh).add (lit 2)).assign 131 (r.pad.trans r.word)
  have hp : 0 < base D q := by have := r.base_le;omega
  obtain ⟨t,ht,ht',hg⟩ := raise_spec (k := 10) I (write_eq n 131 (base D q)) hp r.word
  have hs := he.seq ht
  exact ⟨t,hs,ht',fun i hi => (hg i hi).trans (write_ne hi ..)⟩

end DSA.RAM.Grouping.Bridge
