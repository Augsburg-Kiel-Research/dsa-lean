/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Integer
public import DSA.RAMIteration

@[expose] public section

namespace DSA.RAM.Exact

/-! A state is a (K+1)-digit word. The high digit is a bound
on all heights used so far. The other K digits are bottoms. A
power-of-two radix makes the positions accessible by shifts. -/

variable (K : ℕ)

def width := (K*K).size
def radix := 2 ^ width K
def place (j : ℕ) := 2 ^ (j * width K)
def states := place K (K+1)
def digit (q j : ℕ) := q / place K j % radix K
def cap (q : ℕ) := q / place K K

theorem width_ok : K^2 < radix K := by
  rw [sq]
  exact Nat.size_le.mp le_rfl

theorem rad_pos : 0 < radix K := Nat.pow_pos (by decide)
theorem place_pos (j : ℕ) : 0 < place K j := Nat.pow_pos (by decide)
theorem states_pos : 0 < states K := place_pos K (K+1)

theorem place_zero : place K 0 = 1 := by simp [place]
theorem place_succ (j : ℕ) : place K (j+1) = radix K * place K j := by
  rw [place,place,radix,add_mul,one_mul,pow_add,mul_comm]

theorem cap_mono {p q : ℕ} (h : p ≤ q) : cap K p ≤ cap K q := Nat.div_le_div_right h

theorem cap_lt {q : ℕ} (h : q < states K) : cap K q < radix K := by
  rw [states,place_succ] at h
  exact (Nat.div_lt_iff_lt_mul (place_pos K _)).mpr h

def word (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => f j * place K j + word f j

variable {K} {f : ℕ → ℕ} {n i : ℕ}

theorem word_lt (hf : ∀ j < n, f j < radix K) : word K f n < place K n := by
  induction n with
  | zero => rw [word,place_zero]; decide
  | succ n ih =>
    rw [word,place_succ]
    have h := ih (fun j hj => hf j (by omega))
    have ht := Nat.mul_le_mul_right (place K n) (show f n + 1 ≤ radix K from hf n (by omega))
    rw [add_mul,one_mul] at ht
    omega

theorem top (hf : ∀ j < n, f j < radix K) :
    word K f (n+1) / place K n = f n := by
  rw [word,mul_comm (f n),Nat.mul_add_div (place_pos K _),Nat.div_eq_of_lt (word_lt hf),add_zero]

theorem unchanged (hi : i < n) :
    digit K (word K f (n+1)) i = digit K (word K f n) i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he : place K (i+1+m) = place K m * radix K * place K i := by
    rw [show place K (i+1+m) = place K m * place K (i+1) by
      simp only [place,add_mul,pow_add]; rw [mul_comm],place_succ,mul_assoc]
  unfold digit
  rw [word,he,← mul_assoc,← mul_assoc,mul_comm _ (place K i)]
  rw [Nat.mul_add_div (place_pos K _),Nat.mul_add_mod_self_right]

theorem word_digit (hf : ∀ j < n, f j < radix K) (hi : i < n) :
    digit K (word K f n) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [unchanged h,ih (fun j hj => hf j (by omega)) h]
    · have he : i = n := by omega
      subst i
      rw [digit,top (fun j hj => hf j (by omega)),Nat.mod_eq_of_lt (hf n (by omega))]

end DSA.RAM.Exact
