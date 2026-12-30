/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSort
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DSA.RAM.Network
variable {α : Type} {v : α → ℚ} {x y z : ℕ → α} {b d k m : ℕ}

/-! The layout of a merge in memory. A lane reads one record every
d words, with no assumption that its first index is a multiple of d.
The two recursive inputs occupy the even and odd positions. -/

def lane (x : ℕ → α) (b d : ℕ) : ℕ → List α
  | 0 => []
  | n+1 => x b :: lane x (b+d) d n

@[simp] theorem lane_length (x : ℕ → α) (b d n : ℕ) : (lane x b d n).length = n := by
  induction n generalizing b <;> simp [lane, *]

theorem lane_add (x : ℕ → α) (b d m n : ℕ) :
    lane x b d (m+n) = lane x b d m ++ lane x (b+m*d) d n := by
  induction m generalizing b with
  | zero => simp [lane]
  | succ m ih =>
    rw [Nat.succ_add,lane,ih,lane,List.cons_append]
    rw [show b+d+m*d = b+(m+1)*d by ring]

theorem lane_split (x : ℕ → α) (b d m : ℕ) :
    split (lane x b d (m*2)) = (lane x b (2*d) m,lane x (b+d) (2*d) m) := by
  induction m generalizing b with
  | zero => simp [lane,split]
  | succ m ih =>
    rw [Nat.succ_mul]
    simp only [lane,split,ih,show b+d+d = b+2*d by ring,show b+2*d+d = b+d+2*d by ring]

theorem lane_congr (h : ∀ i < m, x (b+i*d) = y (b+i*d)) :
    lane x b d m = lane y b d m := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    have he := h 0 (Nat.succ_pos _)
    simp only [zero_mul,add_zero] at he
    rw [lane,lane,he]
    congr 1
    apply ih
    intro i hi
    rw [show b+d+i*d = b+(i+1)*d by ring]
    exact h _ (Nat.succ_lt_succ hi)

def cmp (v : α → ℚ) (a c : α) := if v a < v c then (a,c) else (c,a)

/-- Consecutive pairs in one lane. The test condition in the RAM
uses strict comparison, including in the case of ties. -/
def Pairs (v : α → ℚ) (b d m : ℕ) (x y : ℕ → α) :=
  ∀ j < m, let i := b + j*(2*d)
           (y i,y (i+d)) = cmp v (x i) (x (i+d))

theorem Pairs.head (h : Pairs v b d (m+1) x y) :
    (y b,y (b+d)) = cmp v (x b) (x (b+d)) := by simpa using h 0 (Nat.succ_pos _)

theorem Pairs.tail (h : Pairs v b d (m+1) x y) :
    Pairs v (b+2*d) d m x y := by
  intro j hj
  simpa only [show b+(j+1)*(2*d) = b+2*d+j*(2*d) by ring] using h _ (Nat.succ_lt_succ hj)

theorem Pairs.layer (h : Pairs v b d m x y) :
    lane y b d (m*2) = Network.layer v (lane x b (2*d) m) (lane x (b+d) (2*d) m) := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    have hh := h.head
    rw [Nat.succ_mul]
    simp only [lane,Network.layer,show b+d+d = b+2*d by ring,
      show b+d+2*d = b+2*d+d by ring,ih h.tail]
    unfold cmp at hh
    split at hh <;> rename_i ha <;> simp [ha,(Prod.mk.inj hh).1,(Prod.mk.inj hh).2]

end DSA.RAM.Network
