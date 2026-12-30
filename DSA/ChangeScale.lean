/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeRow

@[expose] public section

/-!
# Scales for the two-slot reduction and the two error estimates
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable {p : Params} {s b : ℕ}

structure Scale (p : Params) (s b : ℕ) where
  L : ℕ
  positive : 0 < L
  grid : p.M = L*s^4
  size : (256*((b:ℚ)+1)/p.a)^2 ≤ s
  fill : 16/(p.a*Box.rho 1) ≤ s

theorem square_log {s : ℕ} (hs : 256 ≤ s) : (s.log2+2)^2 ≤ s := by
  have hn : s ≠ 0 := by omega
  have hk : 8 ≤ s.log2 := (Nat.le_log2 hn).mpr hs
  suffices ∀ k : ℕ, 8 ≤ k → (k+2)^2 ≤ 2^k from
    (this _ hk).trans (Nat.log2_self_le hn)
  intro k hk'
  induction k, hk' using Nat.le_induction with
  | base => decide
  | succ k h ih => rw [pow_succ 2 k]; nlinarith

namespace Scale
variable (q : Scale p s b)

def v := 1/((q.L:ℝ)*s)

include q

theorem big : 256 ≤ s := by
  have hh : 256 ≤ 256*((b:ℚ)+1)/p.a :=
    (le_div_iff₀ p.pos).mpr (by linarith [p.lim,Nat.cast_nonneg (α := ℚ) b])
  have := q.size
  exact_mod_cast (show (256:ℚ) ≤ s by nlinarith)

theorem pos : 0 < s := lt_of_lt_of_le (by decide) q.big

theorem vp : 0 < q.v := by
  have := q.positive
  have := q.pos
  unfold v
  positivity

omit q in
theorem a_pos (p : Params) : 0 < (p.a:ℝ) := by exact_mod_cast p.pos

omit q in
theorem w_pos (p : Params) : 0 < (p.W:ℝ) := by exact_mod_cast p.wp

theorem w_eq : (p.W:ℝ) = 1 / ((q.L:ℝ)*s^4) := by
  unfold Params.W
  rw [q.grid]
  push_cast
  rfl

theorem w_le : (p.W:ℝ) ≤ q.v := by
  have := q.positive
  have := q.pos
  rw [q.w_eq,v]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (show s ≤ s^4 by simpa using Nat.pow_le_pow_right q.pos (show 1 ≤ 4 by decide)))
      (Nat.cast_nonneg _)

theorem u_le : (p.u:ℝ) ≤ q.v := by
  apply le_trans _ q.w_le
  have hh := p.qv (k := 1) p.queues
  have hw : p.a*p.W ≤ p.W := mul_le_of_le_one_left p.wp.le (by linarith [p.lim])
  exact_mod_cast (show p.u ≤ p.W by push_cast at hh; linarith [p.uv,p.wp])

theorem fill_bound (hH : 1 ≤ H) : q.v ≤ (Box.rho 1:ℝ) * (p.a*H/16) := by
  have hL : 1 ≤ (q.L:ℝ) := by exact_mod_cast q.positive
  have hs : 0 < (s:ℝ) := by exact_mod_cast q.pos
  have hp := Box.rho_pos (by decide : (0:ℚ) < 1)
  have hh : 16 ≤ (s:ℝ)*(p.a*Box.rho 1) := by
    exact_mod_cast (div_le_iff₀ (mul_pos p.pos hp)).mp q.fill
  have hu := mul_le_mul_of_nonneg_right hH (by linarith : 0 ≤ (s:ℝ)*(p.a*Box.rho 1))
  apply le_trans (one_div_le_one_div_of_le hs (le_mul_of_one_le_left hs.le hL))
  rw [div_le_iff₀ hs]
  linarith

theorem charge_bound : 256*((charge s b:ℕ):ℝ) ≤ p.a*s := by
  have hs : (((s.log2:ℝ)+2)^2) ≤ s := by exact_mod_cast square_log q.big
  have hh : (256*((b:ℝ)+1)/(p.a:ℝ))^2 ≤ s := by exact_mod_cast q.size
  have hp := (a_pos p)
  have h := mul_le_mul hs hh (by positivity) (by positivity)
  rw [← mul_pow] at h
  have hk : (s.log2+2:ℝ)*(256*((b:ℝ)+1)/(p.a:ℝ)) ≤ s := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  rw [← mul_div_assoc,div_le_iff₀ hp] at hk
  unfold charge
  push_cast
  linarith

theorem basic_bound : 256*((b:ℝ)+1) ≤ p.a*s := by
  apply le_trans _ q.charge_bound
  unfold charge
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) s.log2,Nat.cast_nonneg (α := ℝ) b]

theorem removed_error (hH : 1 ≤ H) :
    2*H*q.L*(charge s b * (2*q.v)) ≤ p.a*H/16 := by
  have hL := q.positive
  have hs : 0 < (s:ℝ) := by exact_mod_cast q.pos
  have ha := (a_pos p)
  have hb := mul_le_mul_of_nonneg_left q.charge_bound (by linarith : 0 ≤ H)
  unfold v
  field_simp
  nlinarith [show 0 ≤ H * (charge s b:ℝ) from mul_nonneg (by linarith) (by positivity)]

def step (p : Params) (s b : ℕ) := (↑(2*len s:ℕ)*((b:ℝ)*p.W) + 2*p.W)

omit q in
theorem step_nonneg : 0 ≤ step p s b := by
  have := (w_pos p)
  unfold step
  positivity

theorem path_error (hH : 1 ≤ H) :
    2*H*q.L*s*step p s b + p.W ≤ p.a*H/4 := by
  have hL : 1 ≤ (q.L:ℝ) := by exact_mod_cast q.positive
  have hs : 1 ≤ (s:ℝ) := by exact_mod_cast q.pos
  have hp : 1 ≤ H*q.L*s :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH hL) hs
  have hw := le_mul_of_one_le_left (w_pos p).le hp
  apply le_trans (add_le_add_right hw _)
  have hh : 256*((b:ℝ)+1) ≤ p.a*s^2 :=
    q.basic_bound.trans (mul_le_mul_of_nonneg_left (by nlinarith) (a_pos p).le)
  calc
    _ ≤ 64*H*q.L*s^2*((b:ℝ)+1)*p.W := by
      have hh' : 2*(↑(2*len s:ℕ)*(b:ℝ)+2)+1 ≤ 64*s*((b:ℝ)+1) := by
        unfold len
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) b]
      have h := mul_le_mul_of_nonneg_left hh'
        (show 0 ≤ H*q.L*s*p.W from mul_nonneg (by linarith) (w_pos p).le)
      unfold step
      linarith
    _ ≤ p.a*H/4 := by
      rw [q.w_eq]
      have hL' := q.positive
      have hs' := q.pos
      have hH' : 0 < H := by linarith
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) b]

end Scale
end
end DSA.Batch.Change
