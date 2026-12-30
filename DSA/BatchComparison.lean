/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchAggregate
public import DSA.BoxLayout

@[expose] public section

/-!
# Comparison rectangles

The horizontal endpoints, addresses, widths and fractions of the
comparison are real. Only the original input needs finite encodings.
We charge a rectangle only when its time window contains the slot.
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι ρ : Type} [Fintype ρ]

def Separate (y h z k : ℝ) := y+h ≤ z ∨ z+k ≤ y

theorem Separate.swap {y h z k : ℝ} (p : Separate y h z k) : Separate z k y h := p.symm

structure Comparison (X : Instance ι) (S : Finset ι) (W H Z : ℝ) (ρ : Type) [Fintype ρ] where
  height : 1 ≤ H
  cost : 0 ≤ Z
  windows : ρ → Window
  width : ρ → ℝ
  start : ρ → ℝ
  wide : ∀ r, W ≤ width r
  valid : ∀ r, 0 ≤ start r ∧ start r + width r ≤ H
  apart : ∀ r s, r ≠ s → ∀ t, (windows r).live t → (windows s).live t →
    Separate (start r) (width r) (start s) (width s)
  address : ι → ℝ
  bounds : ∀ i ∉ S, 0 ≤ address i ∧ address i + X.height i ≤ H
  big : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → X.Meet i j →
    Separate (address i) (X.height i) (address j) (X.height j)
  free : ∀ i ∉ S, ∀ r t, X.Active i t → (windows r).live t →
    Separate (address i) (X.height i) (start r) (width r)
  share : ι → Option ρ → ℝ
  portions : Portions X S windows share
  rooms : ∀ r t, atTime X S share (some r) t ≤ width r
  extra : ∀ t, atTime X S share none t ≤ Z

variable {X : Instance ι} {S : Finset ι} {W H Z a V : ℝ}

namespace Comparison
variable (C : Comparison X S W H Z ρ)

theorem simultaneous (hw : 0 < W) (t : ℚ) :
    ((present C.windows t).card:ℝ)*W ≤ H := by
  suffices hs : ∀ (T : Finset ρ), T ⊆ present C.windows t → ∀ u : ℝ, 0 ≤ u →
      (∀ r ∈ T, C.start r + C.width r ≤ u) → (T.card:ℝ)*W ≤ u from
    hs _ (Subset.refl _) H (zero_le_one.trans C.height) (fun r _ => (C.valid r).2)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT u hu h
    by_cases he : T.Nonempty
    · obtain ⟨r,hr,hmax⟩ := exists_max_image T C.start he
      have ht (s : ρ) (hs : s ∈ T.erase r) : C.start s + C.width s ≤ C.start r := by
        obtain ⟨hne,hs⟩ := mem_erase.mp hs
        have hh := C.apart s r hne t (mem_filter.mp (hT hs)).2 (mem_filter.mp (hT hr)).2
        exact hh.resolve_right (not_le.mpr ((hmax s hs).trans_lt
          (lt_add_of_pos_right _ (hw.trans_le (C.wide r)))))
      have hl := ih _ (erase_ssubset hr) ((erase_subset _ _).trans hT) _ (C.valid r).1 ht
      have heq : (T.card:ℝ) = ((T.erase r).card:ℝ)+1 := by
        exact_mod_cast (card_erase_add_one hr).symm
      rw [heq,add_mul,one_mul]
      exact (add_le_add hl (C.wide r)).trans (h r hr)
    · simpa [not_nonempty_iff_eq_empty.mp he] using hu

def cap (a : ℝ) : Option ρ → ℝ
  | none => (1+a)*Z+a*H
  | some r => (1+2*a)*C.width r

def base (a : ℝ) : Option ρ → ℝ
  | none => (1+2*a)*H
  | some r => (1+2*a)*C.start r

theorem enough (ha : 0 ≤ a) (ha' : a ≤ 1/100) (hw : 0 < W) (hw' : W ≤ 1)
    {Q : ℕ} (hV : Q*V ≤ a*W/32) (r : Option ρ) (t : ℚ) :
    (1+a)*(atTime X S C.share r t + allowance C.windows t r * (Q:ℝ)*V) ≤ C.cap a r := by
  have hh := zero_le_one.trans C.height
  have hl : 1+a ≤ 2 := by linarith
  have h₀ : 0 ≤ allowance C.windows t r := by cases r <;> unfold allowance <;> positivity
  rw [mul_assoc (allowance _ _ _),mul_add]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hV h₀) (by positivity : 0 ≤ 1+a)) _).trans
  apply (add_le_add_right (mul_le_mul_of_nonneg_right hl (by positivity)) _).trans
  cases r with
  | none =>
    apply (add_le_add_left (mul_le_mul_of_nonneg_left (C.extra t) (by positivity : 0 ≤ 1+a)) _).trans
    rw [cap,allowance]
    linarith [mul_le_mul_of_nonneg_left (C.simultaneous hw t) ha,
      mul_le_mul_of_nonneg_left (hw'.trans C.height) ha,mul_nonneg ha hh]
  | some r =>
    apply (add_le_add_left (mul_le_mul_of_nonneg_left (C.rooms r t) (by positivity : 0 ≤ 1+a)) _).trans
    rw [cap,allowance]
    linarith [mul_le_mul_of_nonneg_left (C.wide r) ha,mul_nonneg ha hw.le]

end Comparison
end DSA.Batch
