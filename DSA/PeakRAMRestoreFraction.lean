/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreLayout
public import Mathlib.Algebra.Order.Floor.Semifield
@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

/-! The inverse uses nonnegative natural numerator and denominator
pairs. Keeping only the integer part of the offset after multiplication
by P · R loses no information for the eventual floor. This also gives
a short representation when a layout uses long rational offsets. -/

open DSA.Reduction

variable {n D p r q i u v : ℕ} {a : ℚ} {A : Projection n}

def reciprocal (D : ℕ) := Parameters.precision D (Parameters.base D)
def divisor (D : ℕ) := D * reciprocal D * (reciprocal D)^40

theorem reciprocal_pos (hd : 1024 ≤ D) : 0 < reciprocal D := by
  apply Parameters.precision_pos
  have := Parameters.base_large hd
  omega

theorem divisor_pos (hd : 1024 ≤ D) : 0 < divisor D :=
  Nat.mul_pos (Nat.mul_pos (D_pos hd) (reciprocal_pos hd)) (Nat.pow_pos (reciprocal_pos hd))

theorem factor_eq (hd : 1024 ≤ D) :
    recoverFactor D = ((reciprocal D:ℚ)+1)/divisor D := by
  have hq := reciprocal_pos hd
  have hd' := D_pos hd
  change (1+1/(reciprocal D:ℚ))*(1/↑((reciprocal D)^40:ℕ)/D) = _
  rw [divisor]
  push_cast
  field_simp

def scaled (p r : ℕ) (u : ℚ) := ⌊(p*r:ℕ) * u⌋₊

def code (p r q y u v : ℕ) := (p*r*u/v + p*(q+1)*y)/r

theorem floor_eq (hd : 1024 ≤ D) (p y : ℕ) (ha : 0 ≤ a) :
    address p D y a = (scaled p (divisor D) a + p*(reciprocal D+1)*y)/divisor D := by
  have hr := divisor_pos hd
  have hh : value p D y a =
      ((p*divisor D:ℕ)*a + (↑(p*(reciprocal D+1)*y:ℕ):ℚ))/divisor D := by
    rw [value,factor_eq hd]
    push_cast
    field_simp
    ring
  rw [address,hh,Nat.floor_div_natCast,Nat.floor_add_natCast (by positivity)]
  rfl

theorem scaled_fraction (p r u v : ℕ) : scaled p r ((u:ℚ)/v) = p*r*u/v := by
  rw [scaled,← mul_div_assoc,← Nat.cast_mul,Nat.floor_div_natCast,Nat.floor_natCast]

structure OffsetCode (p D : ℕ) (A : Projection n) where
  num : Fin n → ℕ
  den : Fin n → ℕ
  positive : ∀ i, 0 < den i
  exact : ∀ i, p*divisor D*num i/den i = scaled p (divisor D) (A.offset i)

def pairs (p D : ℕ) (A : Projection n) (num den : Fin n → ℕ)
    (hp : ∀ i, 0 < den i) (h : ∀ i, A.offset i = (num i:ℚ)/den i) : OffsetCode p D A :=
  ⟨num,den,hp,fun i => by rw [h,scaled_fraction]⟩

def short (hp : 0 < p) (hd : 1024 ≤ D) (A : Projection n) : OffsetCode p D A :=
  ⟨fun i => scaled p (divisor D) (A.offset i),fun _ => p*divisor D,
    fun _ => Nat.mul_pos hp (divisor_pos hd),
    fun _ => Nat.mul_div_cancel_left _ (Nat.mul_pos hp (divisor_pos hd))⟩

def OffsetCode.read (c : OffsetCode p D A) (y : Fin A.m → ℕ) (i : Fin n) :=
  code p (divisor D) (reciprocal D) (y (A.owner i)) (c.num i) (c.den i)

theorem OffsetCode.correct (hd : 1024 ≤ D) (c : OffsetCode p D A) (y : Fin A.m → ℕ)
    (ha : ∀ i, 0 ≤ A.offset i) : c.read y = bottoms p D A y := by
  funext i
  rw [read,code,c.exact,bottoms,floor_eq hd _ _ (ha i)]

def OffsetCode.Fits (c : OffsetCode p D A) (U : ℕ) :=
  ∀ i, c.num i ≤ U ∧ c.den i ≤ U

theorem short_bound (hp : 0 < p) (hd : 1024 ≤ D) (ha : ∀ i, A.offset i ≤ 4) :
    (short hp hd A).Fits (4*(p*divisor D)) := by
  intro i
  refine ⟨?_,by change p*divisor D ≤ _;omega⟩
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul 4,Nat.cast_ofNat,mul_comm (4:ℚ)]
  exact mul_le_mul_of_nonneg_left (ha i) (by positivity)

end DSA.RAM.Peak.Restore
