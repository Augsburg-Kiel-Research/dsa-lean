/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMMarks

@[expose] public section

/-!
# Comparing one inherited interval with the next arrival

Registers 6 and 7 hold the inherited interval and registers 8
and 9 the current one. The two flags can only change from zero
to one during a scan.
-/
namespace DSA.RAM.Marks
open Block
open Strips (width narrow two)
open Recover (Store Cmd Reg Base get got get_spec)
open scoped DSA.RAM.Block
variable {n a e j W u k : ℕ} {l r : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {I : Input} {s t : Store}
variable {f : Bits}

structure Ready (I : Input) (l r : ℕ → ℕ) (n a u e : ℕ) (f : Bits) (s : Store) : Prop
    extends Base I n a s where
  saved : s.reg 5 = u
  left : s.reg 6 = l e
  right : s.reg 7 = r e
  used : s.reg 10 = f.used.toNat
  varies : s.reg 11 = f.varies.toNat

structure Loaded (l r : ℕ → ℕ) (j : ℕ) (s : Store) : Prop where
  left : s.reg 8 = l j
  right : s.reg 9 = r j

def read : Cmd := get 8 ▷ get 9
def touch : Test 12 := ⟨.less,6,9⟩
def later : Test 12 := ⟨.less,8,7⟩
def earlier : Test 12 := ⟨.less,8,6⟩
def longer : Test 12 := ⟨.less,7,9⟩
def set (i : Reg) : Cmd := .atom (.intConst i 1)
def mark : Cmd := .cond touch (.cond later (set 10) .skip) .skip
def vary : Cmd := .cond earlier (set 11) (.cond longer (set 11) .skip)

theorem read_spec (h : Ready I l r n a u e f s) (ha : I.size ≤ W)
    (hj : l j ≤ W ∧ r j ≤ W) (ht : Strips.Stream I a (pairs l r (j::xs))) :
    ∃ t, Exec I read s t (16*width W) ∧ Ready I l r n (a+2) u e f t ∧
      Loaded l r j t ∧ t.out = s.out ∧ Strips.Stream I (a+2) (pairs l r xs) := by
  obtain ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩,ht⟩ := ht
  obtain ⟨x₁,q₁⟩ := get_spec 8 (by decide) h.toBase h₁ e₁ ha hj.1
  obtain ⟨x₂,q₂⟩ := get_spec 9 (by decide) q₁ h₂ e₂ ha hj.2
  refine ⟨_,(x₁.seq x₂).weaken (by omega),⟨q₂,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,rfl,ht⟩ <;>
    simp [got,Frame.put,Function.update,h.saved,h.left,h.right,h.used,h.varies]

def marked (l r : ℕ → ℕ) (e j : ℕ) (f : Bits) : Bits :=
  ⟨f.used || (sample l r e j).used,f.varies⟩

theorem mark_spec (h : Ready I l r n a u e f s) (hv : Loaded l r j s)
    (he : l e ≤ W ∧ r e ≤ W) (hj : l j ≤ W ∧ r j ≤ W) :
    ∃ t, Exec I mark s t (12*width W) ∧ Ready I l r n a u e (marked l r e j f) t ∧
      Loaded l r j t ∧ t.out = s.out := by
  have ht : touch.eval s = decide (l e < r j) := by
    simp [touch,Test.eval,compareInt,h.left,hv.right]
  have hl : later.eval s = decide (l j < r e) := by
    simp [later,Test.eval,compareInt,hv.left,h.right]
  have hw := two W
  have hc : touch.cost s ≤ 3*width W := by
    simp only [Test.cost,touch,h.left,hv.right]
    have := narrow he.1
    have := narrow hj.2
    omega
  have hd : later.cost s ≤ 3*width W := by
    simp only [Test.cost,later,hv.left,h.right]
    have := narrow hj.1
    have := narrow he.2
    omega
  by_cases ha : l e < r j
  · have hh := ht.trans (decide_eq_true ha)
    by_cases hb : l j < r e
    · have h₀ := hl.trans (decide_eq_true hb)
      refine ⟨_,(Exec.yes hh (Exec.yes h₀ (Exec.const I s 10 1))).weaken ?_,?_,?_,rfl⟩
      · rw [show bits 1 = 2 from rfl];omega
      · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
          simp [Frame.put,Function.update,h.zero,h.one,h.addr,h.span,h.size,h.saved,h.left,h.right,
            h.varies,marked,sample,ha,hb]
      · constructor <;> simp [Frame.put,Function.update,hv.left,hv.right]
    · have h₀ := hl.trans (decide_eq_false hb)
      have hf : marked l r e j f = f := by simp [marked,sample,hb]
      exact ⟨s,(Exec.yes hh (Exec.no h₀ (Exec.skip _))).weaken (by omega),hf.symm ▸ h,hv,rfl⟩
  · have hf : marked l r e j f = f := by simp [marked,sample,ha]
    exact ⟨s,(Exec.no (ht.trans (decide_eq_false ha)) (Exec.skip _)).weaken (by omega),
      hf.symm ▸ h,hv,rfl⟩

end DSA.RAM.Marks
