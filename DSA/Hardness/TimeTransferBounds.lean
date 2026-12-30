/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TimeTransferRates

@[expose] public section

/-!
# Running time of the composed decision procedure

The two arguments of a time function are the parameter and the bit
length. A single exponent of the polynomial must work at all parameter
values. Padding the length by two absorbs fixed multiplicative constants.
The call bound includes preprocessing, reading the answer and the
small inputs handled without a call (use a dummy length of zero).
-/

namespace DSA.Hardness.TimeTransfer

open Filter Asymptotics
noncomputable section

abbrev Time := ℕ → ℕ → ℕ

def HasExponent (T : Time) (e : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ s n : ℕ, (T s n : ℝ) ≤ (2 : ℝ)^(e s) * ((n:ℝ)+2)^k

def BigTime (T : Time) (f : ℕ → ℝ) : Prop :=
  ∃ e, e =O[atTop] f ∧ HasExponent T e

def LittleTime (T : Time) (f : ℕ → ℝ) : Prop :=
  ∃ e, e =o[atTop] f ∧ HasExponent T e

/-- The arithmetic hypotheses on a single call. No assumption is made
about how a time function varies when the reduction output gets shorter. -/
def OneCall (σ : ℕ → ℕ) (T U : Time) : Prop :=
  ∃ p q : ℕ, ∀ S n, ∃ l, l+2 ≤ (n+2)^p ∧ T S n ≤ (U (σ S) l + 1)*(n+2)^q

variable {T U : Time} {σ : ℕ → ℕ} {e f g : ℕ → ℝ} {C : ℕ} {δ p a : ℝ}

theorem absorb {u n l : ℕ} {x : ℝ} {p k : ℕ} (size : l+2 ≤ (n+2)^p)
    (time : (u : ℝ) ≤ (2 : ℝ)^x * ((l:ℝ)+2)^k) :
    (u : ℝ)+1 ≤ (2 : ℝ)^|x| * ((n:ℝ)+2)^(p*k+1) := by
  let Z := (2 : ℝ)^|x| * ((n:ℝ)+2)^(p*k)
  have size' : (l:ℝ)+2 ≤ ((n:ℝ)+2)^p := by exact_mod_cast size
  have nh : 1 ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have z : 1 ≤ Z := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow one_le_two (abs_nonneg _)) (one_le_pow₀ nh)
  have ht : (u : ℝ) ≤ Z := by
    unfold Z
    rw [pow_mul]
    exact time.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (le_abs_self _))
      (pow_le_pow_left₀ (by positivity) size' k) (by positivity) (by positivity))
  rw [pow_succ,← mul_assoc]
  calc
    _ ≤ Z + Z := add_le_add ht z
    _ = Z*2 := (mul_two _).symm
    _ ≤ Z*((n:ℝ)+2) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Nat.cast_nonneg _)) (zero_le_one.trans z)

theorem OneCall.bound (call : OneCall σ T U) (t : HasExponent U e) :
    HasExponent T (fun S => |e (σ S)|) := by
  obtain ⟨p,q,h⟩ := call
  obtain ⟨k,ht⟩ := t
  refine ⟨p*k+1+q,fun S n => ?_⟩
  obtain ⟨l,hl,le⟩ := h S n
  have cmp := Nat.cast_le (α := ℝ) |>.mpr le
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at cmp
  rw [pow_add,← mul_assoc]
  exact cmp.trans (mul_le_mul_of_nonneg_right (absorb hl (ht (σ S) l)) (by positivity))

theorem OneCall.big (call : OneCall σ T U) (t : BigTime U f)
    (lim : Tendsto σ atTop atTop) (rate : (f ∘ σ) =O[atTop] g) : BigTime T g := by
  obtain ⟨_,h,t⟩ := t
  exact ⟨_,((h.comp_tendsto lim).trans rate).abs_left,call.bound t⟩

theorem OneCall.little (call : OneCall σ T U) (t : LittleTime U f)
    (lim : Tendsto σ atTop atTop) (rate : (f ∘ σ) =O[atTop] g) : LittleTime T g := by
  obtain ⟨_,h,t⟩ := t
  exact ⟨_,((h.comp_tendsto lim).trans_isBigO rate).abs_left,call.bound t⟩

theorem OneCall.sh (call : OneCall (denom C) T U) (hC : 0 < C) (hδ : δ ≤ 1)
    (t : BigTime U (shRate C δ)) : BigTime T (power (1-δ)) :=
  call.big t (tends hC) (sh_est hC hδ)

theorem OneCall.weak (call : OneCall (denom C) T U) (hC : 0 < C) (hp : 0 < p)
    (hg : g =o[atTop] (fun n : ℕ => (n : ℝ))) (t : BigTime U (doubleRate g)) :
    BigTime T (power p) :=
  call.big t (tends hC) (weak_est hC hp hg)

theorem OneCall.qp (call : OneCall (denom C) T U) (hC : 0 < C) (hp : 0 ≤ p)
    (t : BigTime U (power p)) : BigTime T (quasi p) :=
  call.big t (tends hC) (qp_est C hp)

theorem OneCall.logarithmic (call : OneCall (denom C) T U) (hC : 0 < C) (ha : 0 ≤ a)
    (t : LittleTime U (parameter C a)) : LittleTime T (scaled a) :=
  call.little t (tends hC) (log_est hC ha)

theorem OneCall.superlog (call : OneCall (denom C) T U) (hC : 0 < C) (ha : 0 ≤ a)
    (hg : ∀ c : ℝ, ∀ᶠ d : ℕ in atTop, c*lg d ≤ g d)
    (t : BigTime U (doubleRate (fun d => (d : ℝ)/C - g d))) :
    LittleTime T (scaled a) := by
  obtain ⟨e,he,ht⟩ := t
  exact call.logarithmic hC ha ⟨e,he.trans_isLittleO (TimeTransfer.superlog C a hg),ht⟩

end
end DSA.Hardness.TimeTransfer
