/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMDecision
public import DSA.RAMPartial

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a h d : ℕ} {x : Table}

def item (v : Key) (x : Table) (n i : ℕ) := if i < n then weight v (x i) else 0
def stepCost (v : Key) (x : Table) (n L d a : ℕ) :=
  selectCost n (2*L) + (swapCost n (2*L) (item v x n a + item v x n (a+d)) +
    6*(cap n+1)) + (3*cap n+1)

def scanStep : Cmd :=
  (residue ▷ decidePair swapBlock) ▷ .atom (.intBinary .add 6 6 1)

structure Current (v : Key) (x : Table) (n h d a : ℕ) (s : Store) : Prop where
  ctrl : Control s n h d a
  empty : s.out = []
  arr : ∃ y, Partial v n h d a x y ∧ Holds s y n

structure Valid (v : Key) (x : Table) (n L h d : ℕ) : Prop where
  stride : 0 < d
  short : d ≤ h
  pos : 0 < h
  half : h ≤ n
  divides : 2*h ∣ n
  small : TableOK x n
  total : volume v x n ≤ L

theorem Valid.single (q : Valid v x n L h d) {i : ℕ} (hi : i < n) :
    weight v (x i) ≤ L :=
  (Finset.single_le_sum (f := fun i => weight v (x i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)).trans q.total

theorem do_pair (hp : Packed I v n) (q : Valid v x n L h d) (ha : a < n)
    (hs : Current v x n h d a s) :
    ∃ t, Exec I (if Left h d a then swapBlock else .skip) s t
      (swapCost n (2*L) (item v x n a + item v x n (a+d))) ∧ Control t n h d a ∧
      t.out = [] ∧ ∃ y, Partial v n h d (a+1) x y ∧ Holds t y n := by
  obtain ⟨y,hy,hm⟩ := hs.arr
  split
  · rename_i hl
    have hn := hl.bound q.stride q.divides ha
    obtain ⟨hi,hj⟩ := hy.before q.stride hl hn
    have hc : weight v (x a) + weight v (x (a+d)) ≤ 2*L :=
      (Nat.add_le_add (q.single ha) (q.single hn)).trans_eq (two_mul _).symm
    obtain ⟨t,he,ht,ho,hw⟩ := swap_spec hp hs.ctrl ((hm a ha).trans (congrArg _ hi))
      ((hm (a+d) hn).trans (congrArg _ hj)) hn (q.small _ ha) (q.small _ hn) q.half hc
    rw [item,item,ite_eq_left ha,ite_eq_left hn]
    exact ⟨t,he,ht,ho.trans hs.empty,_,hy.after q.stride hl,hm.update _ _ _ hw⟩
  · rename_i hl
    exact ⟨s,(Exec.skip _).weaken (Nat.zero_le _),hs.ctrl,hs.empty,y,hy.skip hl,hm⟩

theorem step_spec (hp : Packed I v n) (q : Valid v x n L h d) (ha : a < n)
    (hs : Current v x n h d a s) :
    ∃ u, Exec I scanStep s u (stepCost v x n L d a) ∧ Current v x n h d (a+1) u := by
  obtain ⟨r,he,hr,hc⟩ := residue_spec I (2*L) hs.ctrl ha q.stride (q.short.trans q.half) q.pos q.half
  have hh : Current v x n h d a r := by
    obtain ⟨y,hy,hm⟩ := hs.arr
    exact ⟨hs.ctrl.same hr,hr.out.trans hs.empty,y,hy,fun i hi => by rw [hr.mem,hm i hi]⟩
  obtain ⟨t,hg,ht,ho,y,hy,hm⟩ := do_pair hp q ha hh
  have hb := decide_spec hh.ctrl hc ha (q.short.trans q.half) q.half hg
  have hj := Exec.binary I t .add 6 6 1 (by simp)
  have hc' : price .add a 1 = bits a + bits 1 + bits (a+1:ℕ) := by
    rw [price,evaluateInt,Nat.cast_add,Nat.cast_one]
  rw [ht.index,ht.one,hc',show evaluateInt .add a 1 = ↑(a+1:ℕ) by simp [evaluateInt]] at hj
  refine ⟨_,((he.seq hb).seq hj).weaken ?_,?_,ho,y,hy,hm⟩
  · have := short (n := n) (i := a) (by omega)
    have := short (n := n) (i := a+1) (by omega)
    have : bits 1 ≤ cap n := short (n := n) (i := 1) (by omega)
    unfold stepCost
    omega
  · constructor <;> simp [Frame.put,Function.update,ht.zero,ht.one,ht.two,ht.count,ht.half,ht.stride]

end DSA.RAM.Sorting
