/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinBuckets
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

/-!
# One common slot and equal outside heights

Use separate row grids for the two sides. With maximum outside
height B, let w = B(1+floor(sqrt(L/B))). Then (w-B)² ≤ LB and
the explicit bound is L+4w+5B. If the central intervals have k
common endpoint orders the alternative bound is L+(2k+1)B.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

variable {ι γ : Type} [Fintype ι] [Naming ι] [LinearOrder γ]
variable {X : Instance ι} {t H B b c w : ℚ} {tag : ι → γ}

def width (L B : ℚ) : ℚ := ((Nat.sqrt ⌊L/B⌋₊:ℚ)+1)*B

theorem width_ok {L : ℚ} (hl : 0 ≤ L) (hb : 0 < B) :
    0 < width L B ∧ L*B ≤ (width L B)^2 ∧ (width L B-B)^2 ≤ L*B := by
  let k := Nat.sqrt ⌊L/B⌋₊
  have ha : (k : ℚ)*k ≤ L/B :=
    (Nat.cast_mul (α := ℚ) k k).ge.trans ((Nat.cast_le.mpr (Nat.sqrt_le _)).trans
      (Nat.floor_le (div_nonneg hl hb.le)))
  have hx : L/B < ((k:ℚ)+1)*(k+1) := by
    apply (Nat.lt_floor_add_one (L/B)).trans_le
    exact_mod_cast (show ⌊L/B⌋₊+1 ≤ (k+1)*(k+1) from Nat.lt_succ_sqrt _)
  have he : width L B = ((k:ℚ)+1)*B := rfl
  rw [he]
  refine ⟨by positivity,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hb).mp hx).le hb.le
    linarith
  · have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mp ha) hb.le
    linarith

omit [Naming ι] in
theorem count_bound (X : Instance ι) (hw : 0 < w) (hb : 0 < b) (h : X.peak*b ≤ w^2) :
    ((range (count X w)).card:ℚ) * (2*b) ≤ 4*w+4*b := by
  have hf := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg X.peak_nonneg hw.le))
  have hg : (⌊X.peak/w⌋₊ : ℚ)*b ≤ w := by
    apply le_of_mul_le_mul_right _ hw
    linarith [mul_le_mul_of_nonneg_right hf hb.le]
  rw [card_range,count]
  push_cast
  linarith

theorem right_pass (hc : 0 < c) (hw : 0 < w) (hs : X.peak*c ≤ w^2)
    (he : ∀ i ∈ side X t true, X.height i = c) (hh : X.peak+4*w+5*c ≤ H) :
    ∃ z, Extension X t H (position X t (bucket X t w)) true z := by
  apply covered_extension hc he (D := ((range (count X w)).card:ℚ)*(2*c))
    (by linarith [count_bound X hw hc hs])
  intro i hi
  exact groups_cover hc (Or.inl (right.mp hi).le) _ (bucket_bound hw)

theorem one_slot_width (hb : 0 < b) (hc : 0 < c) (hw : 0 < w) (hs : X.peak*c ≤ w^2)
    (hl : ∀ i ∈ side X t false, X.height i = b)
    (hr : ∀ i ∈ side X t true, X.height i = c)
    (hh : X.peak+4*w+5*max b c ≤ H) : X.Feasible H := by
  obtain ⟨u,hu⟩ := right_pass hc hw hs hr (H := H) (by linarith [le_max_right b c])
  have he : X.peak+(2*w+2*b)+b ≤ H := by linarith [le_max_left b c]
  obtain ⟨z,hz⟩ := covered_extension (y := position X t (bucket X t w)) hb hl he
    (fun i hi => left_cover X hb hw ((last_lt X i).le.trans (left.mp hi)))
  exact combine (stack (rank_inj _ _) (by linarith) _) hz hu

theorem one_slot (hb : 0 < b) (hc : 0 < c)
    (hl : ∀ i ∈ side X t false, X.height i = b)
    (hr : ∀ i ∈ side X t true, X.height i = c) :
    X.Feasible ((X.peak + 4*width X.peak (max b c) + 5*max b c : ℚ) : ℝ) := by
  obtain ⟨hw,hs,_⟩ := width_ok X.peak_nonneg (lt_max_of_lt_left hb)
  exact one_slot_width hb hc hw ((mul_le_mul_of_nonneg_left (le_max_right b c)
    X.peak_nonneg).trans hs) hl hr le_rfl

theorem endpoint_orders (hb : 0 < b) (hc : 0 < c)
    (hl : ∀ i ∈ side X t false, X.height i = b)
    (hr : ∀ i ∈ side X t true, X.height i = c)
    (ho : Ordered X t tag) (A : Finset γ) (ha : ∀ i ∈ X.live t, tag i ∈ A) :
    X.Feasible ((X.peak + (2*A.card+1)*max b c : ℚ) : ℝ) := by
  let H := X.peak + (2*A.card+1)*max b c
  have limit (x : ℚ) (hx : x ≤ max b c) : X.peak+A.card*(2*x)+x ≤ H := by
    have hh := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℚ) A.card)
    unfold H
    linarith
  obtain ⟨z,hz⟩ := covered_extension hb hl (limit _ (le_max_left b c))
    (fun _ _ => groups_cover hb (Or.inr ho) A ha)
  obtain ⟨u,hu⟩ := covered_extension hc hr (limit _ (le_max_right b c))
    (fun _ _ => groups_cover hc (Or.inr ho) A ha)
  have he := limit _ (le_max_left b c)
  have hw := mul_nonneg (Nat.cast_nonneg (α := ℚ) A.card) hb.le
  exact combine (stack (rank_inj _ _) (by linarith) _) hz hu

end DSA.Join.Pivot
