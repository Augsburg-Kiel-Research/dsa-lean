/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMDestinations

@[expose] public section

/-!
# Comparing one job with the next mark

Register 7 is the next one-based mark position, 8 counts marks at
or before the start, and 9 remembers the first match.
-/
namespace DSA.RAM.Dispatch
open Block Box
open Box.Fast (Stable)
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k i : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store} {ms ls rs : List ℚ} {m : ℚ}

structure Ready (I : Input) (l r : ℕ → ℕ) (n a i u j k : ℕ) (s : Store) : Prop
    extends Base I n a s where
  left : s.reg 5 = l i
  right : s.reg 6 = r i
  pos : s.reg 7 = u
  num : s.reg 8 = j
  code : s.reg 9 = k

def advance : Cmd := .atom (.intBinary .add 7 7 1)
def read : Cmd := .atom (.inputWord 10 7)
def past : Test 12 := ⟨.lessEqual,10,5⟩
def unset : Test 12 := ⟨.equal,9,0⟩
def arrived : Test 12 := ⟨.lessEqual,5,10⟩
def present : Test 12 := ⟨.less,10,6⟩
def increase : Cmd := .cond past (.atom (.intBinary .add 8 8 1)) .skip
def choose : Cmd :=
  .cond unset (.cond arrived (.cond present (.atom (.intMove 9 7)) .skip) .skip) .skip
def shift (X : Instance ℕ) (i j : ℕ) (m : ℚ) := if m ≤ X.start i then j+1 else j
def offer (X : Instance ℕ) (i u k : ℕ) (m : ℚ) := if k = 0 ∧ X.Active i m then u else k

theorem read_spec (h : Ready I l r n a i u j k s) (ha : I.size ≤ W)
    (hu : u < I.size) (he : I[u] = (mark m : ℤ)) (hm : mark m ≤ W) :
    ∃ t, Exec I read s t (4*width W) ∧ Ready I l r n a i u j k t ∧
      t.reg 10 = mark m ∧ t.out = s.out := by
  have hh := Exec.read I s 10 7 u h.pos hu
  rw [he] at hh
  refine ⟨_,hh.weaken ?_,?_,by simp [Frame.put],rfl⟩
  · have := narrow (hu.le.trans ha)
    have := narrow hm
    have := two W
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp [Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.left,h.right,
        h.pos,h.num,h.code]

theorem increase_spec (hx : Recover.Ranked X l r) (h : Ready I l r n a i u j k s)
    (ht : s.reg 10 = mark m) (hm : (mark m:ℚ) = m ∧ mark m ≤ W)
    (hi : l i ≤ W) (hj : j+1 ≤ W) :
    ∃ t, Exec I increase s t (8*width W) ∧ Ready I l r n a i u (shift X i j m) k t ∧
      t.reg 10 = mark m ∧ t.out = s.out := by
  have he : past.eval s = decide (m ≤ X.start i) := by
    have ha : mark m ≤ l i ↔ m ≤ X.start i := by
      rw [← Nat.cast_le (α:=ℚ),hm.1,hx.start]
    simp [past,Test.eval,compareInt,ht,h.left,ha]
  have hw := two W
  have hc : past.cost s ≤ 3*width W := by
    simp only [Test.cost,past,ht,h.left]
    have := narrow hm.2
    have := narrow hi
    omega
  by_cases hh : m ≤ X.start i
  · have hb := Exec.binary I s .add 8 8 1 (by simp)
    rw [h.num,h.one,show evaluateInt .add j 1 = (j+1:ℕ) by simp [evaluateInt]] at hb
    refine ⟨_,(Exec.yes (he.trans (decide_eq_true hh)) hb).weaken ?_,?_,?_,rfl⟩
    · have := Strips.inc_price hj
      omega
    · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
        simp [Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.left,h.right,
          h.pos,shift,hh,h.code]
    · simp [Frame.put,Function.update,ht]
  · refine ⟨s,(Exec.no (he.trans (decide_eq_false hh)) (Exec.skip _)).weaken (by omega),
      ?_,ht,rfl⟩
    simpa [shift,hh] using h

theorem choose_spec (hx : Recover.Ranked X l r) (h : Ready I l r n a i u j k s)
    (ht : s.reg 10 = mark m) (hm : (mark m:ℚ) = m ∧ mark m ≤ W)
    (hi : l i ≤ W ∧ r i ≤ W) (hk : k ≤ W) (hu : u ≤ W) :
    ∃ t, Exec I choose s t (16*width W) ∧ Ready I l r n a i u j (offer X i u k m) t ∧
      t.out = s.out := by
  have he : unset.eval s = decide (k = 0) := by
    simp [unset,Test.eval,compareInt,h.code,h.zero]
  have hl : arrived.eval s = decide (X.start i ≤ m) := by
    have ha : l i ≤ mark m ↔ X.start i ≤ m := by
      rw [← Nat.cast_le (α:=ℚ),hm.1,hx.start]
    simp [arrived,Test.eval,compareInt,ht,h.left,ha]
  have hr : present.eval s = decide (m < X.stop i) := by
    have ha : mark m < r i ↔ m < X.stop i := by
      rw [← Nat.cast_lt (α:=ℚ),hm.1,hx.stop]
    simp [present,Test.eval,compareInt,ht,h.right,ha]
  have hw := two W
  have hb := narrow hm.2
  have hc : unset.cost s ≤ 3*width W := by
    simp only [Test.cost,unset,h.code,h.zero,show bits 0 = 1 from rfl]
    have := narrow hk
    omega
  have h₁ : arrived.cost s ≤ 3*width W := by
    simp only [Test.cost,arrived,h.left,ht]
    have := narrow hi.1
    omega
  have h₂ : present.cost s ≤ 3*width W := by
    simp only [Test.cost,present,ht,h.right]
    have := narrow hi.2
    omega
  by_cases hh : k = 0 ∧ X.Active i m
  · have hmove := Exec.move I s 9 7
    rw [h.pos] at hmove
    refine ⟨_,(Exec.yes (he.trans (decide_eq_true hh.1))
      (Exec.yes (hl.trans (decide_eq_true hh.2.1))
        (Exec.yes (hr.trans (decide_eq_true hh.2.2)) hmove))).weaken ?_,?_,rfl⟩
    · have := narrow hu
      omega
    · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
        simp [Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.left,h.right,
          h.pos,h.num,offer,hh]
  · rw [offer,ite_eq_right hh]
    refine ⟨s,?_,h,rfl⟩
    by_cases hz : k = 0
    · by_cases ha : X.start i ≤ m
      · have ht' : ¬ m < X.stop i := fun hu => hh ⟨hz,ha,hu⟩
        exact (Exec.yes (he.trans (decide_eq_true hz)) (Exec.yes (hl.trans (decide_eq_true ha))
          (Exec.no (hr.trans (decide_eq_false ht')) (Exec.skip _)))).weaken (by omega)
      · exact (Exec.yes (he.trans (decide_eq_true hz))
          (Exec.no (hl.trans (decide_eq_false ha)) (Exec.skip _))).weaken (by omega)
    · exact (Exec.no (he.trans (decide_eq_false hz)) (Exec.skip _)).weaken (by omega)

theorem advance_spec (h : Ready I l r n a i u j k s) (hu : u+1 ≤ W) :
    ∃ t, Exec I advance s t (4*width W) ∧ Ready I l r n a i (u+1) j k t ∧
      t.out = s.out := by
  have hb := Exec.binary I s .add 7 7 1 (by simp)
  rw [h.pos,h.one,show evaluateInt .add u 1 = (u+1:ℕ) by simp [evaluateInt]] at hb
  refine ⟨_,hb.weaken ?_,?_,rfl⟩
  · have := Strips.inc_price hu
    have := two W
    omega
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp [Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.left,h.right,
        h.num,h.code]

end DSA.RAM.Dispatch
