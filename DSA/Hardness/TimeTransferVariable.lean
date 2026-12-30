/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TimeTransferPeak

@[expose] public section

/-!
# Image peaks varying among inputs of the same size

Different formulas of size S can give different peaks. We maximize the
absolute exponent over a finite interval of possible peaks. Only the
upper bound on the peak depends on S alone.
-/

namespace DSA.Hardness.TimeTransfer
open Finset Filter

def PeakCall (p : ℝ) (T U : Time) : Prop :=
  ∃ H, PeakBound H p ∧ ∃ b q : ℕ, ∀ S n, ∃ k l, 2 ≤ k ∧ k ≤ H S ∧
    l+2 ≤ (n+2)^b ∧ T S n ≤ (U k l + 1)*(n+2)^q

variable {T U : Time} {p a δ : ℝ} {e : ℕ → ℝ}

theorem PeakCall.bound (call : PeakCall p T U) (t : HasExponent U e) :
    ∃ K : ℕ → ℕ, PeakBound K p ∧ HasExponent T (fun S => |e (K S)|) := by
  obtain ⟨H,⟨A,hA,hH⟩,b,q,h⟩ := call
  obtain ⟨m,ht⟩ := t
  have pick (S : ℕ) : ∃ k ∈ Icc 2 (H S), ∀ j ∈ Icc 2 (H S), |e j| ≤ |e k| := by
    obtain ⟨k,_,lo,hi,_⟩ := h S 0
    exact exists_max_image _ (fun j => |e j|) ⟨k,mem_Icc.mpr ⟨lo,hi⟩⟩
  choose K hk hm using pick
  refine ⟨K,⟨A,hA,?_⟩,b*m+1+q,fun S n => ?_⟩
  · filter_upwards [hH] with S hs
    obtain ⟨lo,hi⟩ := mem_Icc.mp (hk S)
    exact ⟨lo,(Nat.cast_le.mpr hi).trans hs.2⟩
  · obtain ⟨k,l,lo,hi,hl,le⟩ := h S n
    have cmp := Nat.cast_le (α := ℝ) |>.mpr le
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat] at cmp
    rw [pow_add,← mul_assoc]
    refine cmp.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (absorb hl (ht k l)).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le one_le_two (hm S k (mem_Icc.mpr ⟨lo,hi⟩)))
      (by positivity))

theorem PeakCall.sh (call : PeakCall p T U) (hδ : 0 < δ) (hd : δ ≤ 1)
    (t : BigTime U (power (1-δ))) : BigTime T (power (1-δ/2)) := by
  obtain ⟨_,he,ht⟩ := t
  obtain ⟨_,hK,h⟩ := call.bound ht
  exact ⟨_,(hK.big hδ hd he).abs_left,h⟩

theorem PeakCall.logarithmic (call : PeakCall p T U) (ha : 0 ≤ p+a)
    (t : LittleTime U (scaled (p+a))) : LittleTime T (scaled a) := by
  obtain ⟨_,he,ht⟩ := t
  obtain ⟨_,hK,h⟩ := call.bound ht
  exact ⟨_,(hK.little ha he).abs_left,h⟩

end DSA.Hardness.TimeTransfer
