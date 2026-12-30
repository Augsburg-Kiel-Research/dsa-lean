/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelinePort
@[expose] public section

namespace DSA.RAM.Peak.Pipeline.Bank
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Serial multi-bank RAM. A node runs a fixed, ordinary binary RAM on
the bank produced by its child. A fork runs two emitters successively
into one destination bank. An emitter can write only by executing an
emit instruction. Reading a raw input twice re-executes its transfer.
Both branches of a fork are charged, even for identical subtrees. -/

inductive Network
  | left
  | right
  | cpu (p : Program) (source : Network)
  | fork (a b : Network)
  | whenEmpty (a b : Network)

namespace Network

def size : Network → ℕ
  | .left | .right => 1
  | .cpu _ a => size a + 1
  | .fork a b | .whenEmpty a b => size a + size b + 1

structure State where
  ok : Bool
  out : List ℤ
  time : ℕ

def run (I J : Input) (k : ℕ) : Network → State
  | .left => ⟨true,I.toList,1⟩
  | .right => ⟨true,J.toList,1⟩
  | .cpu p src =>
    let a := run I J k src
    let b := runStage p a.out.toArray k
    ⟨a.ok && b.ok,b.values,a.time+b.time+1⟩
  | .fork a b =>
    let x := run I J k a
    let y := run I J k b
    ⟨x.ok && y.ok,x.out++y.out,x.time+y.time+1⟩
  | .whenEmpty a b =>
    let r := if I.size = 0 then run I J k a else run I J k b
    ⟨r.ok,r.out,r.time + (3*bits I.size+10)⟩

/-- Only emitted words can be concatenated at a port. -/
def emits : Network → Bool
  | .left | .right => false
  | .cpu _ _ => true
  | .fork a b | .whenEmpty a b => emits a && emits b

def wired : Network → Bool
  | .left | .right => true
  | .cpu _ a => wired a
  | .fork a b => wired a && wired b && emits a && emits b
  | .whenEmpty a b => wired a && wired b

def cut (a : Network) (c : Index) (b : Bool) := cpu (port b c).program a
def take (a : Network) (n : ℕ) := cut a (.fixed n) true
def drop (a : Network) (n : ℕ) := cut a (.fixed n) false

end Network

variable {T k t n : ℕ} {a b : Network} {I J : Input} {x y : List ℤ} {p : Program} {c : Index}

def unitTime (T : ℕ) := fee T + 1

theorem unit_pos (T : ℕ) : 0 < unitTime T := Nat.succ_pos _
theorem cost_le (T : ℕ) : T ≤ fee T := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  omega

structure Executes (I J : Input) (T k : ℕ) (a : Network) (x : List ℤ) : Prop where
  ok : (a.run I J k).ok = true
  result : (a.run I J k).out = x
  time : (a.run I J k).time ≤ a.size * unitTime T

theorem left (I J : Input) (T k : ℕ) : Executes I J T k .left I.toList :=
  ⟨rfl,rfl,by rw [Network.size,one_mul];exact unit_pos _⟩

theorem right (I J : Input) (T k : ℕ) : Executes I J T k .right J.toList :=
  ⟨rfl,rfl,by rw [Network.size,one_mul];exact unit_pos _⟩

theorem Executes.cpu (h : Executes I J T k a x) (g : Call p x.toArray y t) (ht : t ≤ fee T)
    (hk : fee T ≤ k) : Executes I J T k (.cpu p a) y := by
  have he := g.observe (ht.trans hk)
  constructor <;> simp only [Network.run,h.result,h.ok,he,Bool.and_self,Network.size]
  rw [add_mul,one_mul]
  rw [Nat.add_assoc];exact Nat.add_le_add h.time (Nat.succ_le_succ ht)

theorem Executes.launch (h : Executes I J T k a x) (g : Call p x.toArray y t) (ht : t ≤ T)
    (hk : fee T ≤ k) : Executes I J T k (.cpu p a) y := h.cpu g (ht.trans (cost_le T)) hk

theorem Executes.fork (h : Executes I J T k a x) (g : Executes I J T k b y) :
    Executes I J T k (.fork a b) (x++y) := by
  constructor <;> simp only [Network.run,h.result,h.ok,g.result,g.ok,Bool.and_self,Network.size]
  rw [add_mul,add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add h.time g.time) (unit_pos _)

theorem Executes.cut (h : Executes I J T k a x) (hc : Good c x.toArray)
    (hx : volume x ≤ T) (hk : fee T ≤ k) (b : Bool) :
    Executes I J T k (a.cut c b) (select b (index c x.toArray) x.toArray) := by
  obtain ⟨t,ht,hu⟩ := port_call (T := T) (by rwa [input_volume]) hc b
  exact h.cpu ht hu hk

theorem Executes.take (h : Executes I J T k a x) (n : ℕ)
    (hx : volume x ≤ T) (hk : fee T ≤ k) (hn : n ≤ 5 := by decide) :
    Executes I J T k (a.take n) (x.take n) := by
  have he := h.cut (c := .fixed n) hn hx hk true
  simpa only [Network.take,select,index,ite_true,List.toList_toArray] using he

theorem Executes.drop (h : Executes I J T k a x) (n : ℕ)
    (hx : volume x ≤ T) (hk : fee T ≤ k) (hn : n ≤ 5 := by decide) :
    Executes I J T k (a.drop n) (x.drop n) := by
  have he := h.cut (c := .fixed n) hn hx hk false
  simpa only [Network.drop,select,index,Bool.false_eq_true,ite_false,List.toList_toArray] using he

theorem Executes.asInput (h : Executes I J T k a x) {U : Input} (he : x.toArray = U) :
    Executes I J T k a U.toList := by
  rw [← he,List.toList_toArray];exact h

theorem Executes.launchArray {U : Input} (h : Executes I J T k a U.toList)
    (g : Call p U y t) (ht : t ≤ T) (hk : fee T ≤ k) :
    Executes I J T k (.cpu p a) y :=
  h.launch (by rw [Array.toArray_toList];exact g) ht hk

theorem checkCost (h : inputLength I ≤ T) : 3*bits I.size+10 ≤ unitTime T := by
  have hs := (Height.words_le I).trans h
  have hh := small (show I.size ≤ T+1 by omega)
  have := pos T
  have := cube T
  have hu : Q T^3 ≤ (T+1)*Q T^3 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [unitTime,fee,mul_assoc]
  omega

theorem Executes.yes (h : Executes I J T k a x) (he : I.size = 0) (ht : inputLength I ≤ T)
    (b : Network) : Executes I J T k (.whenEmpty a b) x := by
  constructor <;> simp only [Network.run,ite_eq_left he,h.ok,h.result,Network.size]
  rw [add_mul,one_mul]
  exact Nat.add_le_add (h.time.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))) (checkCost ht)

theorem Executes.no (h : Executes I J T k b x) (he : I.size ≠ 0) (ht : inputLength I ≤ T)
    (a : Network) : Executes I J T k (.whenEmpty a b) x := by
  constructor <;> simp only [Network.run,ite_eq_right he,h.ok,h.result,Network.size]
  rw [add_mul,one_mul]
  exact Nat.add_le_add (h.time.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))) (checkCost ht)

end DSA.RAM.Peak.Pipeline.Bank
