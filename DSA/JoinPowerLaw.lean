/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinIntegerTheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Reduction from the real-power estimates as stated

One may weaken an arbitrary positive saving δ to 1/⌈1/δ⌉ at
peak at least one. Rounding the other constants upwards then
gives the integral-power hypotheses used by the tape machines.
-/
namespace DSA.Join.BatchPair
open Finset
open scoped Classical

variable {ι τ κ : Type} [Fintype ι] [Fintype τ] [Fintype κ]
    {X : Instance ι} {Y : Instance τ} {f : ι → τ} {tag : τ → κ} {q : κ}
    {R : ℚ} {c m δ : ℝ}

/-- The other requests can be arbitrary. Only the marked
lifetimes must be ordered by both endpoints. -/
structure Pairs (X : Instance ι) (Y : Instance τ) (f : ι → τ) (P : τ → Prop)
    (R : ℚ) : Prop where
  formed : Formed X Y f
  bound : 1 ≤ R
  minimum : ∀ i, 1/R ≤ X.height i
  units : ∀ i, P (f i) → X.height i = 1
  multiplicity : ∀ j, (fiber f j).card = if P j then 2 else 1
  ordered : ∀ i j, P i → P j → Y.start i < Y.start j → Y.stop i ≤ Y.stop j

omit [Fintype τ] [Fintype κ] in
theorem pairs (op : Operation X Y f tag q R) : Pairs X Y f (fun j => tag j = q) R :=
  ⟨op.formed,op.bound,op.minimum,op.units,op.multiplicity,
    fun i j hi hj => (op.queues i j (hi.trans hj.symm)).2⟩

def PairTarget (c m δ : ℝ) :=
  ∀ {α β : Type} [Fintype α] [Fintype β]
    {A : Instance α} {B : Instance β} {g : α → β} {P : β → Prop} {s : ℚ},
    Pairs A B g P s → 1 ≤ A.peak →
    opt B-opt A ≤ c * (s:ℝ)^m * (A.peak:ℝ)^(1-δ)

def LabeledTarget (c m δ : ℝ) :=
  ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {A : Instance α} {B : Instance β} {g : α → β} {r : β → γ} {i : γ} {s : ℚ},
    Operation A B g r i s → 1 ≤ A.peak →
    opt B-opt A ≤ c * (Fintype.card γ * (s:ℝ))^m * (A.peak:ℝ)^(1-δ)

def IntegerTarget (c m δ : ℝ) :=
  ∀ {α β : Type} [Fintype α] [Fintype β]
    {A : Instance α} {B : Instance β} {g : α → β} {P : β → Prop} {r : ℕ},
    Units.Operation A B g P r → 1 ≤ A.peak →
    opt B-opt A ≤ c * (r:ℝ)^m * (A.peak:ℝ)^(1-δ)

theorem power_estimate {x K u : ℝ} (hc : 0 < c) (hd : 0 < δ)
    (hx : 0 ≤ x) (hk : 1 ≤ K) (hu : 1 ≤ u)
    (h : x ≤ c*u^m*K^(1-δ)) :
    (x/K)^⌈1/δ⌉₊ * K ≤ ((⌈c⌉₊:ℝ)*u^⌈m⌉₊)^⌈1/δ⌉₊ := by
  let d := ⌈1/δ⌉₊
  let a := (⌈c⌉₊:ℝ)*u^⌈m⌉₊
  have hp := zero_lt_one.trans_le hk
  have hv := zero_lt_one.trans_le hu
  have ha : c*u^m ≤ a := by
    refine mul_le_mul (Nat.le_ceil c) ?_ (Real.rpow_nonneg hv.le _) (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil _)
  have he : x/K ≤ a/K^δ := by
    rw [Real.rpow_sub hp,Real.rpow_one] at h
    apply (div_le_div_of_nonneg_right
      (h.trans (mul_le_mul_of_nonneg_right ha (by positivity))) hp.le).trans
    have := Real.rpow_pos_of_pos hp δ
    exact le_of_eq (by field_simp)
  have hl : 1 ≤ δ*d := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hK : K ≤ (K^δ)^d := by
    rw [← Real.rpow_mul_natCast hp.le]
    exact (Real.rpow_one K).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hk hl)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hx hp.le) he d) hp.le).trans
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hK (pow_nonneg (by unfold a; positivity) d)

theorem labeled_reduction (hc : 0 < c) (hd : 0 < δ) (h : LabeledTarget c m δ) :
    Tape.Single := by
  refine one_queue_reduction (c := ⌈c⌉₊) (m := ⌈m⌉₊) ?_ (Nat.ceil_pos.mpr (one_div_pos.mpr hd))
  intro α β γ _ _ _ A B g r i s op hk
  let : Nonempty γ := ⟨i⟩
  have hu : 1 ≤ (Fintype.card γ:ℝ)*(s:ℝ) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos (α := γ))
      (by exact_mod_cast op.bound)
  exact power_estimate hc hd (sub_nonneg.mpr op.formed.monotone)
    (by exact_mod_cast hk) hu (h op hk)

theorem pair_reduction (hc : 0 < c) (hm : 0 ≤ m) (hd : 0 < δ)
    (h : PairTarget c m δ) : Tape.Single := by
  apply labeled_reduction (m := m) hc hd
  intro α β γ _ _ _ A B g r i s op hk
  let : Nonempty γ := ⟨i⟩
  have hs : (1:ℝ) ≤ s := by exact_mod_cast op.bound
  have hv := zero_le_one.trans hs
  have hu := le_mul_of_one_le_left hv
    (by exact_mod_cast Fintype.card_pos (α := γ) : 1 ≤ (Fintype.card γ:ℝ))
  have hp := Rat.cast_nonneg (K := ℝ) |>.mpr A.peak_nonneg
  exact (h (pairs op) hk).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv hu hm) hc.le)
    (Real.rpow_nonneg hp _))

theorem integer_reduction (hc : 0 < c) (hd : 0 < δ)
    (h : IntegerTarget c m δ) : Tape.Single := by
  refine adding_one_unit (c := ⌈c⌉₊) (m := ⌈m⌉₊) ?_ (Nat.ceil_pos.mpr (one_div_pos.mpr hd))
  intro α β _ _ A B g P r op hk
  have hu : 1 ≤ (r:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans op.length)
  exact power_estimate hc hd (sub_nonneg.mpr op.formed.monotone)
    (by exact_mod_cast hk) hu (h op hk)

end DSA.Join.BatchPair
