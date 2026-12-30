/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMStripOrder
public import DSA.BoxRAMComponents

@[expose] public section
namespace DSA.RAM.UnitHeap
open Box Box.Fast
variable {n a b s k i j d W : ℕ} {xs ys zs : List ℕ} {gs ps : List (List ℕ)} {X : Instance ℕ}

variable {l r : ℕ → ℕ} {u v : ℕ × ℕ}

def stripDigit (W : ℕ) (l r : ℕ → ℕ) (u : ℕ × ℕ) :=
  if u.2%2 = 0 then W-r u.1 else l u.1

def stripKey (W : ℕ) (l r : ℕ → ℕ) (u : ℕ × ℕ) :=
  u.2*W + stripDigit W l r u

theorem strip_digit_lt (h : Recover.Ranked X l r) (hu : l u.1 < W) :
    stripDigit W l r u < W := by
  have hh : l u.1 < r u.1 := by
    have := X.valid u.1
    rwa [h.start,h.stop,Nat.cast_lt] at this
  unfold stripDigit
  split <;> omega

theorem strip_key_lt (h : Recover.Ranked X l r) (hu : l u.1 < W)
    (hi : u.2 < n) :
    stripKey W l r u < n*W := by
  have hv := Nat.mul_le_mul_right W hi
  rw [Nat.succ_mul] at hv
  exact (Nat.add_lt_add_left (strip_digit_lt h hu) _).trans_le hv

theorem strip_key_le (h : Recover.Ranked X l r)
    (hu : l u.1 < W ∧ r u.1 ≤ W) (hv : l v.1 < W ∧ r v.1 ≤ W) :
    decide (stripKey W l r u ≤ stripKey W l r v) = (byStrip X).rel u v := by
  rcases lt_trichotomy u.2 v.2 with hh | hh | hh
  · have hs : stripKey W l r u ≤ stripKey W l r v :=
      (strip_key_lt h hu.1 hh).le.trans (Nat.le_add_right _ _)
    simp [byStrip,hh,hs]
  · have hc : stripKey W l r u ≤ stripKey W l r v ↔
        stripDigit W l r u ≤ stripDigit W l r v := by
      unfold stripKey
      rw [hh,Nat.add_le_add_iff_left]
    rw [Bool.eq_iff_iff,decide_eq_true_eq,hc]
    by_cases hz : v.2%2 = 0
    · simp [stripDigit,byStrip,stripOrder,hh,hz,endOrder,h.stop]
      omega
    · simp [stripDigit,byStrip,stripOrder,hh,hz,startOrder,h.start]
  · have hs : stripKey W l r v < stripKey W l r u :=
      (strip_key_lt h hv.1 hh).trans_le (Nat.le_add_right _ _)
    simp [byStrip,hh.not_gt,hh.ne',hs.not_ge]

theorem square_size (W : ℕ) : (W*W).size ≤ W.size + W.size := by
  rw [Nat.size_le,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self W) (Nat.lt_size_self W)

end DSA.RAM.UnitHeap
