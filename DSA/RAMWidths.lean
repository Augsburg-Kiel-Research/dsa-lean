/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMHalve

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a h d k r : ℕ} {x y : Table}

def widen : Cmd :=
  .atom (.intMove 5 4) ▷ pass ▷ remaining ▷ .atom (.intBinary .add 4 4 4)

theorem widen_spec (hp : Packed I v n) (q : Valid v y n L (2^k) (2^k))
    (hc : Control s n (2^k) d n) (ho : s.out = []) (hm : Holds s y n)
    (g : Schedule v n k x y) :
    ∃ t z, Exec I widen s t ((k+2)*unitCost n L) ∧ Control t n (2^(k+1)) 1 n ∧
      t.out = [] ∧ Holds t z n ∧ TableOK z n ∧ volume v z n ≤ L ∧ Schedule v n (k+1) x z := by
  have he := Exec.move I s 5 4
  rw [hc.half] at he
  have hc' : Control (s.put 5 (2^k:ℕ)) n (2^k) (2^k) n := by
    constructor <;> simp [Frame.put,Function.update,hc.zero,hc.one,hc.two,hc.count,hc.half,hc.index]
  obtain ⟨u,w,hp',hu,ho',hw,hw',hv,hs⟩ := pass_spec hp q hc' ho hm
  obtain ⟨t,z,hr,ht,ho'',hm',hz,hl,hg⟩ := halve_spec hp
    ⟨q.stride,q.short,q.pos,q.half,q.divides,hw',hv.le.trans q.total⟩ hu ho' hw
    (by simp : 2^k = 2^0*2^k) (.start hs)
  rw [zero_add] at hg
  have hd := Exec.binary I t .add 4 4 4 (by simp)
  rw [ht.half,doubled,← pow_succ'] at hd
  refine ⟨_,z,(he.seq (hp'.seq (hr.seq hd))).weaken ?_,?_,ho'',hm',hz,hl,g.step hg⟩
  · rw [Nat.succ_mul (k+1)]
    have := short (n := n) (i := 2^k) (by have := q.half;omega)
    have := price_double n q.half
    unfold unitCost
    omega
  · constructor <;> simp [Frame.put,Function.update,ht.zero,ht.one,ht.two,ht.count,ht.index,ht.stride]

def widths : Cmd := .loop ⟨.less,4,3⟩ widen

theorem widths_spec (hp : Packed I v n) (hn : n = 2^(k+r)) (hc : Control s n (2^k) d n)
    (ho : s.out = []) (hm : Holds s y n) (hs : TableOK y n) (hl : volume v y n ≤ L)
    (g : Schedule v n k x y) :
    ∃ t z, Exec I widths s t ((r+1)*((k+r+3)*unitCost n L)) ∧ (∃ e, Control t n n e n) ∧
      t.out = [] ∧ Holds t z n ∧ TableOK z n ∧ volume v z n ≤ L ∧ Schedule v n (k+r) x z := by
  induction r generalizing k s y d with
  | zero =>
    rw [add_zero] at hn
    rw [← hn] at hc
    have ht : (Test.mk .less 4 3).eval s = false := by simp [Test.eval,compareInt,hc.count,hc.half]
    refine ⟨s,y,Exec.weaken (.done ht) ?_,⟨d,hc⟩,ho,hm,hs,hl,g⟩
    rw [Test.cost,hc.half,hc.count,zero_add,one_mul,Nat.succ_mul]
    have := short (n := n) (i := n) (by omega)
    unfold unitCost
    omega
  | succ r ih =>
    have hn' : n = 2^(k+1+r) := by rwa [show k+1+r=k+(r+1) by omega]
    have hdiv : 2*2^k ∣ n := by rw [hn',pow_add,pow_succ']; exact dvd_mul_right _ _
    have hlt : 2^k < n := by
      rw [hn]
      exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega)
    have ht := counter_test hlt.le hc.half hc.count
    have hpos : 0 < 2^k := by positivity
    obtain ⟨u,w,he,hu,ho',hw,hw',hv,hg⟩ :=
      widen_spec hp ⟨hpos,le_rfl,hpos,hlt.le,hdiv,hs,hl⟩ hc ho hm g
    obtain ⟨t,z,hr,ht',ho'',hm',hz,hl',hg'⟩ := ih hn' hu ho' hw hw' hv hg
    rw [show k+1+r = k+(r+1) by omega] at hg' hr
    refine ⟨t,z,Exec.weaken (.more (ht.1.mpr hlt) he hr) ?_,ht',ho'',hm',hz,hl',hg'⟩
    have hcost : (Test.mk .less 4 3).cost s + 1 ≤ unitCost n L := by
      have := ht.2
      have := short (n := n) (i := n) (by omega)
      unfold unitCost
      omega
    rw [Nat.succ_mul (r+1)]
    have := Nat.mul_le_mul_right (unitCost n L) (show k+3 ≤ k+(r+1)+3 by omega)
    rw [Nat.succ_mul (k+2)] at this
    omega

end DSA.RAM.Sorting
