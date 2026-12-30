/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMUnique

@[expose] public section

/-!
# Random access in the preorder of the balanced mark tree

A list of k sorted marks has a left subtree of length k/2. This
gives direct access to every requested priority index by descending
one branch at a time, without storing a tree or a traversal stack.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}
variable {ms : List ℚ}

def position : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, k, i =>
    if i = 0 then k/2
    else if i ≤ k/2 then position d (k/2) (i-1)
    else (k/2+1) + position d (k-(k/2+1)) (i-(k/2+1))

theorem position_lt (d : ℕ) (hi : i < k) : position d k i < k := by
  induction d generalizing i k with
  | zero => rw [position];omega
  | succ d ih =>
    rw [position]
    split
    · omega
    split
    · have := ih (i:=i-1) (k:=k/2) (by omega)
      omega
    · have := ih (i:=i-(k/2+1)) (k:=k-(k/2+1)) (by omega)
      omega

theorem position_hit (h : ms.length < 2^d) (hi : i < ms.length) :
    (Dispatch.priority d ms)[i]'(by rw [(Dispatch.priority_perm h).length_eq];exact hi) =
      ms[position d ms.length i]'(position_lt _ hi) := by
  suffices hh : (Dispatch.priority d ms)[i]? = ms[position d ms.length i]? by
    have := hi.trans_eq (Dispatch.priority_perm h).length_eq.symm
    rw [List.getElem?_eq_getElem this,List.getElem?_eq_getElem (position_lt d hi)] at hh
    exact Option.some.inj hh
  induction d generalizing ms i with
  | zero => simp at h;subst ms;simp at hi
  | succ d ih =>
    let k := ms.length
    let ls := ms.take (k/2)
    let rs := ms.drop (k/2+1)
    have hm : k/2 < k := by unfold k;omega
    have hl : ls.length = k/2 := by simp [ls,k];omega
    have hr : rs.length = k-(k/2+1) := List.length_drop
    have hp : ms.drop (ms.length/2) = ms[k/2]::rs :=
      List.drop_eq_getElem_cons hm
    have hk : k < 2^d * 2 := by rw [←pow_succ];exact h
    have h₁ : ls.length < 2^d := by omega
    have h₂ : rs.length < 2^d := by omega
    have hc : i < k := hi
    rw [Dispatch.priority,hp,position]
    change (ms[k/2]::(Dispatch.priority d ls ++ Dispatch.priority d rs))[i]? =
      ms[if i = 0 then k/2 else if i ≤ k/2 then position d (k/2) (i-1)
        else (k/2+1)+position d (k-(k/2+1)) (i-(k/2+1))]?
    cases i with
    | zero => simp [List.getElem?_eq_getElem hm]
    | succ i =>
      have hlen : (Dispatch.priority d ls).length = k/2 :=
        (Dispatch.priority_perm h₁).length_eq.trans hl
      rw [List.getElem?_cons_succ,ite_eq_right (Nat.succ_ne_zero _)]
      by_cases hh : i+1 ≤ k/2
      · rw [ite_eq_left hh,List.getElem?_append_left (by omega),ih h₁ (by omega),Nat.add_sub_cancel]
        have hv := position_lt d (by omega : i < ls.length)
        rw [hl] at hv ⊢
        rw [show ls = ms.take (k/2) from rfl,List.getElem?_take_of_lt hv]
      · rw [ite_eq_right hh,List.getElem?_append_right (by omega),hlen,
          ih h₂ (by omega),hr,show i+1-(k/2+1)=i-k/2 by omega]
        exact List.getElem?_drop

end DSA.RAM.UnitHeap
