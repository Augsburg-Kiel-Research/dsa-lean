/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMPass
public import DSA.RAMRoundCost

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a h d k r : ℕ} {x y : Table}

def divideCost (n : ℕ) := 3*cap n*((3*cap n).log2+1)^2

theorem halved (d : ℕ) : (↑(2*d:ℕ):ℤ)/2 = (d:ℤ) := by
  rw [← show ((2:ℕ):ℤ) = 2 from rfl,← Int.natCast_ediv]
  simp

theorem halve_cost (hd : d ≤ n) : price .div (2*d:ℕ) 2 ≤ divideCost n := by
  refine Round.div_price ?_
  rw [halved]
  have := short (n := n) (i := 2*d) (by omega)
  have := short (n := n) (i := d) (by omega)
  have hh : bits 2 ≤ cap n := short (i := 2) (by omega)
  omega

def remaining : Cmd := .loop ⟨.less,1,5⟩ (.atom (.intBinary .div 5 5 2) ▷ pass)

def unitCost (n L : ℕ) := 8*cap n + divideCost n + scanCost n L + 15

theorem halve_spec (hp : Packed I v n) (q : Valid v y n L h (2^r))
    (hc : Control s n h (2^r) n) (ho : s.out = []) (hm : Holds s y n)
    (hh : h = 2^k*2^r) (g : Sweep v n (2^r) k x y) :
    ∃ t z, Exec I remaining s t ((r+1)*unitCost n L) ∧ Control t n h 1 n ∧
      t.out = [] ∧ Holds t z n ∧ TableOK z n ∧ volume v z n ≤ L ∧ Sweep v n 1 (k+r) x z := by
  induction r generalizing k s y with
  | zero =>
    rw [pow_zero] at hc g
    have ht : (Test.mk .less 1 5).eval s = false := by simp [Test.eval,compareInt,hc.one,hc.stride]
    refine ⟨s,y,Exec.weaken (.done ht) ?_,hc,ho,hm,q.small,q.total,g⟩
    simp only [Test.cost,hc.one,hc.stride,Nat.cast_one,zero_add,one_mul,unitCost]
    have := show bits 1 = 2 from rfl
    omega
  | succ r ih =>
    rw [pow_succ'] at g hc hh q
    have hd : 0 < 2^r := by positivity
    have hn := q.short.trans q.half
    have ht : (Test.mk .less 1 5).eval s = true := by
      simp only [Test.eval,compareInt,hc.one,hc.stride,decide_eq_true_eq]
      omega
    have he := Exec.binary I s .div 5 5 2 (by simp [hc.two])
    rw [hc.stride,hc.two,show evaluateInt .div (2*2^r:ℕ) 2 = ↑(2^r:ℕ) from halved _] at he
    have hc' : Control (s.put 5 (2^r:ℕ)) n h (2^r) n := by
      constructor <;> simp [Frame.put,Function.update,hc.zero,hc.one,hc.two,hc.count,hc.half,hc.index]
    have hh' : h = 2^(k+1)*2^r := by rw [hh]; ring
    have hd' := (show 2^r ≤ 2*2^r by omega).trans q.short
    obtain ⟨u,w,hp',hu,ho',hw,hw',hv,hs⟩ := pass_spec hp
      ⟨hd,hd',q.pos,q.half,q.divides,q.small,q.total⟩ hc' ho hm
    rw [hh'] at hs
    obtain ⟨t,z,hr,ht',ho'',hm',hz,hl,hg⟩ := ih
      ⟨hd,hd',q.pos,q.half,q.divides,hw',hv.le.trans q.total⟩ hu ho' hw hh' (g.step hs)
    rw [show k+1+r = k+(r+1) by omega] at hg
    refine ⟨t,z,Exec.weaken (.more ht (he.seq hp') hr) ?_,ht',ho'',hm',hz,hl,hg⟩
    rw [Nat.succ_mul (r+1),Test.cost,hc.one,hc.stride]
    have := short (i := 2*2^r) (n := n) (by omega)
    have := halve_cost (n := n) (d := 2^r) (by omega)
    have := show bits 1 = 2 from rfl
    unfold unitCost
    omega

end DSA.RAM.Sorting
