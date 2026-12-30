/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMLinear
public import DSA.BoxRAMCursors

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

variable {gs : List (List ℕ)}

theorem linear_at (a b k : ℕ) (hi : i < xs.length) (hj : j < 3) :
    (linear a b k xs)[3*i+j]'(by rw [linear_length];omega) =
    if j = 0 then xs[i] else if j = 1 then a+(k+i)/b else (k+i)%b := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hh := ih (k+1) hi'
      rw [show k+1+i = k+(i+1) by omega] at hh
      simpa only [linear,show 3*(i+1)+j = 3*i+j+1+1+1 by omega,List.getElem_cons_succ] using hh

theorem regular_at (hd : gs.flatten.Nodup) (hr : Regular b gs) (hb : 0 < b)
    (a : ℕ) (hi : i < (ordCode a gs).length) :
    let k := i/3
    let j := i%3
    (ordCode a gs)[i] = if j = 0 then item gs.flatten k
      else if j = 1 then a+k/b else k%b := by
  have hh : i/3 < gs.flatten.length := by rw [ordCode_length] at hi;omega
  have hw := linear_at a b 0 hh (show i%3 < 3 by omega)
  dsimp only
  rw [item_get hh]
  simpa only [linear_eq hb hr hd,zero_add,show 3*(i/3)+i%3 = i by omega] using hw

def groupCode : Recipe :=
  ⟨E.lit 3 * length 161,fun i =>
    let j := i % E.lit 3
    let k := i / E.lit 3
    .less j (.lit 1) (.val (entry 161 k))
      (.less j (.lit 2) (.val (reg 160 + k / reg 132)) (.val (k % reg 132)))⟩

theorem groupCode_spec (hx : Vector m 161 gs.flatten)
    (hd : gs.flatten.Nodup) (hr : Regular b gs) (hb : 0 < b)
    (ha : m 160 = a) (hs : m 132 = b) (hw : ∀ i ∈ gs.flatten, i ≤ B)
    (hg : a+gs.flatten.length ≤ B) (hf : b ≤ B) (I : Words) :
    Describes B I m groupCode (ordCode a gs) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hj
    have hh : i/3 < gs.flatten.length := by rw [ordCode_length] at hi;omega
    rw [regular_at hd hr hb a hi]
    rw [item_get hh]
    split
    · exact hw _ (List.getElem_mem _)
    · split
      · have := Nat.div_le_self (i/3) b
        omega
      · exact (Nat.mod_lt _ hb).le.trans hf
  · intro t ht
    rw [ordCode_length]
    exact (lit 3).mul (ht.vector hx).length
  · intro i hi t ht e he
    have hh : i/3 < gs.flatten.length := by rw [ordCode_length] at hi;omega
    have hk := he.div (lit 3) (by decide)
    have hj := he.mod (lit 3) (by decide)
    rw [regular_at hd hr hb a hi]
    by_cases h₀ : i%3 = 0
    · rw [ite_eq_left h₀,item_get hh]
      exact .yes hj (lit 1) (by omega) (.val ((ht.vector hx).entry hk hh))
    · rw [ite_eq_right h₀]
      refine .no hj (lit 1) (by omega) ?_
      split
      · exact .yes hj (lit 2) (by omega)
          (.val ((register (ht.reg ha)).add (hk.div (register (ht.reg hs)) hb)))
      · exact .no hj (lit 2) (by omega) (.val (hk.mod (register (ht.reg hs)) hb))

def newIndex := reg 160 + (length 161 + (reg 132 - E.lit 1)) / reg 132
def layoutGroups := make 162 groupCode ▷ set (.lit 160) newIndex

theorem layoutGroups_spec (hx : Vector m 161 gs.flatten)
    (hd : gs.flatten.Nodup) (hr : Regular b gs) (hb : 0 < b)
    (ha : m 160 = a) (hs : m 132 = b) (hw : ∀ i ∈ gs.flatten, i ≤ B)
    (hg : a+gs.flatten.length ≤ B) (hf : b ≤ B) (I : Words) :
    Produces B I layoutGroups m (20*(gs.flatten.length+1))
      (fun i => dest 162 i ∨ dest 160 i)
      (fun t => Vector t 162 (ordCode a gs) ∧ t 160 = a + gs.length) := by
  have hg' := groupCode_spec hx hd hr hb ha hs hw hg hf I
  have ht := make_spec (d:=162) hg'
  rw [ordCode_length] at ht
  change Produces _ _ _ _ (tabCost (3*gs.flatten.length) 3) _ _ at ht
  refine ht.step (by tauto) (by unfold tabCost;omega) ?_
  intro t h y
  have hj := register (B:=B) (I:=I) (h.reg hs)
  have he := ((h.vector hx (by decide)).length.add (hj.sub (lit 1) hb)).div hj hb
  have hh : a+gs.length ≤ B := (Nat.add_le_add_left hr.short _).trans hg
  refine (scalar (d:=160) ((register (h.reg ha)).add (he.eq (hr.count hb))) hh).weaken
    (by unfold tabCost;omega) (by tauto) ?_
  exact fun _ hh h' => ⟨hh.vector y (by decide),h'⟩

end DSA.RAM.UnitHeap
