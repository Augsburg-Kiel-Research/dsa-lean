/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMStore

@[expose] public section

namespace DSA.RAM.Exact

open Block
open scoped DSA.RAM.Block

def test (op : Comparison) : Test 32 := ⟨op,scratch 0,scratch 1⟩
def loop (a b : E) (c : Cmd) := pair a b ▷ .loop (test .less) (c ▷ pair a b)

variable {a b : E} {c : Cmd} {B : ℕ} {I : Words} {m n o : Mem} {x y : ℕ}

theorem Ready.cost {s : Store} (hr : Ready B I m a b s) (op : Comparison) :
    2*(limit*unit B) + ((test op).cost s + 1) ≤ tick B := by
  have := hr.left_bits
  have := hr.right_bits
  have := tick_bound B
  simp only [Test.cost,test,hr.left,hr.right,tick,mul_assoc]
  omega

theorem Ready.less {s : Store} (hr : Ready B I m a b s) :
    (test .less).eval s = true ↔ a.val I m < b.val I m := by
  simp [Test.eval,test,compareInt,hr.left,hr.right]

namespace Runs

theorem finish (c : Cmd) (ha : a.safe B I m) (hb : b.safe B I m)
    (ht : b.val I m ≤ a.val I m) (fa : Fit a) (fb : Fit b) :
    Runs B I (loop a b c) m m 1 := by
  intro hi hm s hs
  obtain ⟨t,he,ho,hr⟩ := prepare hi hm hs ha hb fa fb
  have hh : (test .less).eval t = false := by simpa [not_lt.mpr ht] using hr.less
  refine ⟨_,(he.seq (.done hh)).weaken ?_,ho,hr.has,hm⟩
  have := hr.cost .less
  omega

theorem cont (ha : a.safe B I m) (hb : b.safe B I m)
    (ht : a.val I m < b.val I m) (fa : Fit a) (fb : Fit b)
    (u : Runs B I c m n x) (v : Runs B I (loop a b c) n o y) :
    Runs B I (loop a b c) m o (x+1+y) := by
  intro hi hm s hs
  obtain ⟨t,he,ho,hr⟩ := prepare hi hm hs ha hb fa fb
  obtain ⟨p,hp,hpo,hph,hpm⟩ := u hi hm _ hr.has
  obtain ⟨q,hq,hqo,hqh,hqm⟩ := v hi hpm p hph
  have splitSeq {p q : Store} {d e : Cmd} {z : ℕ}
      (h : Exec (encodeInput I) (d ▷ e) p q z) :
      ∃ s r t, Exec (encodeInput I) d p s r ∧ Exec (encodeInput I) e s q t ∧ r+t ≤ z := by
    generalize hg : (d ▷ e) = f at h
    induction h with
    | seq hu hv => cases hg; exact ⟨_,_,_,hu,hv,le_rfl⟩
    | weaken _ hl ih =>
      obtain ⟨s,r,t,hd,he,hc⟩ := ih hg
      exact ⟨s,r,t,hd,he,hc.trans hl⟩
    | _ => cases hg
  obtain ⟨f,r,l,hf,hl,hcost⟩ := splitSeq hq
  refine ⟨q,(he.seq (.more (hr.less.mpr ht) (hp.seq hf) hl)).weaken ?_,hqo.trans
    (hpo.trans ho),hqh,hqm⟩
  rw [add_mul,add_mul,one_mul]
  have := hr.cost .less
  omega

theorem iterate {N w : ℕ} (a b : E) (R : ℕ → Mem → Prop)
    (test : ∀ i ≤ N, ∀ m, R i m →
      a.safe B I m ∧ b.safe B I m ∧ (a.val I m < b.val I m ↔ i < N))
    (body : ∀ i < N, ∀ m, R i m → ∃ n, Runs B I c m n w ∧ R (i+1) n)
    (init : R 0 m) (fa : Fit a := by decide) (fb : Fit b := by decide) :
    ∃ n, Runs B I (loop a b c) m n (N*(w+1)+1) ∧ R N n := by
  suffices hh : ∀ i ≤ N, ∀ m, R i m →
      ∃ n, Runs B I (loop a b c) m n ((N-i)*(w+1)+1) ∧ R N n from
    hh 0 (Nat.zero_le _) m init
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro m hm
    obtain ⟨ha,hb,ht⟩ := test _ le_rfl _ hm
    rw [Nat.sub_self,zero_mul,zero_add]
    exact ⟨m,finish c ha hb (le_of_not_gt (fun h => (Nat.lt_irrefl _ (ht.mp h)))) fa fb,hm⟩
  | of_succ i hi ih =>
    intro m hm
    obtain ⟨ha,hb,ht⟩ := test _ (by omega) _ hm
    obtain ⟨p,hp,hr⟩ := body i hi m hm
    obtain ⟨n,hn,hu⟩ := ih p hr
    refine ⟨n,(cont ha hb (ht.mpr hi) fa fb hp hn).weaken ?_,hu⟩
    rw [show N-i = N-(i+1)+1 by omega,add_mul,one_mul]
    omega

end Runs

end DSA.RAM.Exact
