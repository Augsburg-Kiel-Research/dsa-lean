/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMLane

@[expose] public section

namespace DSA.RAM.Network
variable {α : Type} {v : α → ℚ} {x y z : ℕ → α} {b d k m : ℕ}

/-! In a correction round the first and last positions are untouched.
The right record is the first argument of the comparator, as in the
even stream of the recursive functional specification. -/

def Inner (v : α → ℚ) (b d m : ℕ) (x y : ℕ → α) :=
  ∀ j < m, let i := b + j*(2*d)
           (y i,y (i+d)) = cmp v (x (i+d)) (x i)

theorem Inner.head (h : Inner v b d (m+1) x y) :
    (y b,y (b+d)) = cmp v (x (b+d)) (x b) := by simpa using h 0 (Nat.succ_pos _)

theorem Inner.tail (h : Inner v b d (m+1) x y) :
    Inner v (b+2*d) d m x y := by
  intro j hj
  simpa only [show b+(j+1)*(2*d) = b+2*d+j*(2*d) by ring] using h _ (Nat.succ_lt_succ hj)

theorem lane_succ (x : ℕ → α) (b d n : ℕ) : lane x b d (n+1) = x b :: lane x (b+d) d n := rfl

theorem Inner.layer (h : Inner v b d m x y) (hl : y (b+m*(2*d)) = x (b+m*(2*d))) :
    lane y b d (m*2+1) =
    Network.layer v (lane x (b+d) (2*d) m) (lane x b (2*d) (m+1)) := by
  induction m generalizing b with
  | zero =>
    simp only [zero_mul,add_zero] at hl
    simp [lane,hl,Network.layer]
  | succ m ih =>
    have hh := h.head
    rw [show b+(m+1)*(2*d) = b+2*d+m*(2*d) by ring] at hl
    rw [Nat.succ_mul]
    rw [show m*2+2+1 = m*2+1+1+1 by omega]
    rw [lane_succ y b d,lane_succ y (b+d) d,lane_succ x (b+d) (2*d),lane_succ x b (2*d),Network.layer]
    rw [show b+d+d = b+2*d by ring,show b+d+2*d = b+2*d+d by ring,ih h.tail hl]
    unfold cmp at hh
    split at hh <;> rename_i ha <;> simp [ha,(Prod.mk.inj hh).1,(Prod.mk.inj hh).2]

structure Repair (v : α → ℚ) (b d m : ℕ) (x y : ℕ → α) : Prop where
  start : y b = x b
  inner : Inner v (b+d) d (m-1) x y
  stop : y (b+d+(m-1)*(2*d)) = x (b+d+(m-1)*(2*d))

theorem Repair.result (h : Repair v b d m x y) (hm : 0 < m) :
    lane y b d (m*2) = interleave v (lane x b (2*d) m) (lane x (b+d) (2*d) m) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hl := h.inner.layer h.stop
  simp only [Nat.succ_sub_one] at hl
  rw [Nat.succ_mul,show l*2+2 = l*2+1+1 by omega,lane_succ y b d,h.start,hl,lane_succ x b (2*d),interleave,
    show b+d+d = b+2*d by ring]

end DSA.RAM.Network
