/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupBracket

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd}

def checkMid (p : Cmd) :=
  set (.lit 35) ((reg 38 + reg 39)/E.lit 2) ▷ p ▷ halve

theorem checkMid_spec (hd : Determines B I m probe M x c) (hu : Writes 35 40 m n)
    (h : Bracket x M n) (hb : M ≤ B) :
    ∃ v, Runs B I (checkMid probe) n v (1+(c+2)) ∧ Writes 35 40 m v ∧
      Bracket x M v ∧ v 39 - v 38 ≤ (n 39 - n 38)/2 := by
  let z := (n 38+n 39)/2
  have h0 := h.lower
  have h1 := h.upper
  have h2 := h.max
  have hz : z ≤ M := by unfold z;omega
  have hp := (((register (B := B) (I := I) (rfl : n 38 = n 38)).add
    (register (rfl : n 39 = n 39))).div (lit 2) (by decide)).assign 35 (hz.trans hb)
  have he := hu.set z (by decide : 35 ≤ 35) (by decide)
  obtain ⟨u,hq,hw,ht⟩ := hd _ he (by rw [write_eq];exact hz)
  have ha : u 38 = n 38 := (hw 38 (by omega)).trans (write_ne (by decide) ..)
  have ha' : u 39 = n 39 := (hw 39 (by omega)).trans (write_ne (by decide) ..)
  have hc : u 35 = (write n 35 z) 35 := hw 35 (by omega)
  have hu' : Bracket x M u := ⟨ha.trans_le h0,h1.trans_eq ha'.symm,ha'.trans_le h2⟩
  obtain ⟨v,hr,hw',hv,hl⟩ := halve_spec I hu' (by rw [hc];exact ht)
    (by rw [ha,ha',hc,write_eq]) hb
  rw [ha,ha'] at hl
  have hs := hp.seq (hq.seq hr)
  exact ⟨v,hs,(he.trans (hw.widen (by decide) (by decide))).trans
    (hw'.widen (by decide) (by decide)),hv,hl⟩

def narrow (p : Cmd) := loop (reg 38) (reg 39) (checkMid p)

theorem narrow_spec (hd : Determines B I m probe M x c) (hu : Writes 35 40 m n)
    (h : Bracket x M n) (hb : M ≤ B) (hl : n 39 - n 38 < 2^k) :
    ∃ v, Runs B I (narrow probe) n v (k*(c+4)+1) ∧ Writes 35 40 m v ∧ v 38 = x := by
  induction k generalizing n with
  | zero =>
    have := h.lower
    have := h.upper
    have hf := Runs.finish (B := B) (m := n) (I := I) (a := reg 38) (b := reg 39)
      (checkMid probe) trivial trivial (show n 39 ≤ n 38 by simp at hl;omega)
      (by decide) (by decide)
    exact ⟨n,hf.weaken (by omega),hu,by simp at hl;omega⟩
  | succ k ih =>
    by_cases hlt : n 38 < n 39
    · obtain ⟨u,hr,hw,hb',hs⟩ := checkMid_spec hd hu h hb
      rw [pow_succ] at hl
      obtain ⟨v,hv,hv',he⟩ := ih hw hb' (by omega)
      have hh := Runs.cont (a := reg 38) (b := reg 39) trivial trivial hlt
        (by decide) (by decide) hr hv
      exact ⟨v,hh.weaken (by rw [Nat.succ_mul];omega),hv',he⟩
    · have := h.lower
      have := h.upper
      have hf := Runs.finish (B := B) (m := n) (I := I) (a := reg 38) (b := reg 39)
        (checkMid probe) trivial trivial (not_lt.mp hlt) (by decide) (by decide)
      exact ⟨n,hf.weaken (by omega),hu,by omega⟩

end DSA.RAM.Grouping
