/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SpliceLoad
public import DSA.Hardness.Checkpoints
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Optional unit requests for constant load

At each integral slot add one unit request per unit of missing load.
The list of new requests is determined entirely by the input, without
using any placement. A full initial segment contributes no new jobs.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J : Type} [Fintype J] (P : Prefix J) (K : ℕ)

def extraCount (t : ℕ) := K - ∑ j ∈ P.input.live t, P.height j

abbrev Extra := Σ t : Fin (P.T+1), Fin (P.extraCount K t.val)

def fill : Prefix (J ⊕ P.Extra K) where
  T := P.T
  start := Sum.elim P.start (fun e => e.1.val)
  stop := Sum.elim P.stop (fun e => e.1.val+1)
  height := Sum.elim P.height (fun _ => 1)
  red := Sum.elim P.red (fun _ => true)
  valid := by
    rintro (j | e)
    · exact P.valid j
    · exact Nat.lt_succ_self _
  pos := by
    rintro (j | e)
    · exact P.pos j
    · exact Nat.zero_lt_one
  endBy := by
    rintro (j | e)
    · exact P.endBy j
    · exact Nat.succ_le_succ (Nat.le_of_lt_succ e.1.isLt)

@[simp] theorem fill_horizon : (P.fill K).T = P.T := rfl

@[simp] theorem fill_old_height (j : J) : (P.fill K).height (.inl j) = P.height j := rfl

@[simp] theorem fill_new_height (e : P.Extra K) : (P.fill K).height (.inr e) = 1 := rfl

@[simp] theorem fill_old_active (j : J) (t : ℕ) :
    (P.fill K).Active (.inl j) t ↔ P.Active j t := Iff.rfl

@[simp] theorem fill_new_active (e : P.Extra K) (t : ℕ) :
    (P.fill K).Active (.inr e) t ↔ e.1.val = t := by
  change (e.1.val ≤ t ∧ t < e.1.val+1) ↔ _
  omega

private theorem extra_sum (t : ℕ) (ht : t ≤ P.T) :
    (∑ e : P.Extra K, if e.1.val = t then 1 else 0) = P.extraCount K t := by
  let u : Fin (P.T+1) := ⟨t,Nat.lt_succ_of_le ht⟩
  have slot (j : Fin (P.T+1)) :
      (∑ _ : Fin (P.extraCount K j.val), if j.val = t then 1 else 0) =
        if j = u then P.extraCount K j.val else 0 := by
    by_cases h : j.val = t
    · have eq : j = u := Fin.ext h
      simp [eq,u]
    · have ne : j ≠ u := fun e => h (congrArg Fin.val e)
      simp [h,ne]
  rw [Fintype.sum_sigma]
  simp only [slot, sum_ite_eq', mem_univ, ite_true]
  rfl

theorem fill_load_add (t : ℕ) (ht : t ≤ P.T) :
    (P.fill K).input.load t = P.input.load t + (P.extraCount K t : ℚ) := by
  rw [load_nat, load_nat, ← Nat.cast_add, Nat.cast_inj]
  simp only [Instance.live, sum_filter, active_iff, Fintype.sum_sum_type, fill_old_active,
    fill_new_active, fill_old_height, fill_new_height]
  exact congrArg (_ + ·) (P.extra_sum K t ht)

/-- Every slot of the new instance has the original peak load. -/
theorem fill_full (hk : P.input.peak = K) (t : ℕ) (ht : t ≤ P.T) :
    (P.fill K).input.load t = K := by
  have top := (P.input.load_le_peak t).trans_eq hk
  rw [P.load_nat, Nat.cast_le] at top
  rw [P.fill_load_add K t ht, P.load_nat, ← Nat.cast_add, extraCount, Nat.add_sub_of_le top]

theorem fill_peak (hk : P.input.peak = K) : (P.fill K).input.peak = K := by
  obtain ⟨t,ht,eq⟩ := (P.fill K).peak_at_slot
  exact eq.trans (P.fill_full K hk t ht)

/-- Drop the additional jobs without changing any original address. -/
theorem fill_project {H : ℝ} (hf : (P.fill K).input.Feasible H) : P.input.Feasible H := by
  obtain ⟨y,hy⟩ := hf
  exact ⟨fun j => y (.inl j), hy.nonneg, fun j => hy.bottom (.inl j),
    fun j => hy.top (.inl j), fun i j ne meet =>
      hy.sep (.inl i) (.inl j) (fun h => ne (Sum.inl.inj h)) meet⟩

theorem extra_card :
    Fintype.card (P.Extra K) = ∑ t ∈ range (P.T+1), P.extraCount K t := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range _ _

/-- Only the slots from t₀ onward can contribute new requests.
The statement also covers an empty final segment. -/
theorem extra_card_le {m t₀ : ℕ}
    (initial : ∀ t : ℕ, t < t₀ → t ≤ P.T → P.input.load t = K)
    (late : ∀ t : ℕ, t₀ ≤ t → t ≤ P.T → K ≤ P.input.load t + m) :
    Fintype.card (P.Extra K) ≤ (P.T+1-t₀)*m := by
  let d := min t₀ (P.T+1)
  have cut : d ≤ P.T+1 := min_le_right _ _
  have early : (∑ t ∈ range d, P.extraCount K t) = 0 := by
    refine sum_eq_zero ?_
    intro t ht
    have := mem_range.mp ht
    have eq := initial t (by unfold d at *; omega) (by omega)
    rw [P.load_nat, Nat.cast_inj] at eq
    rw [extraCount, eq, Nat.sub_self]
  rw [P.extra_card, ← sum_range_add_sum_Ico _ cut, early, zero_add]
  have bound (t : ℕ) (ht : t ∈ Ico d (P.T+1)) : P.extraCount K t ≤ m := by
    have := mem_Ico.mp ht
    have le := late t (by unfold d at *; omega) (by omega)
    rw [P.load_nat, ← Nat.cast_add, Nat.cast_le] at le
    unfold extraCount
    omega
  apply (sum_le_sum bound).trans
  rw [sum_const_nat (m := m) (fun _ _ => rfl), Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (by unfold d; omega)

theorem fill_card : Fintype.card (J ⊕ P.Extra K) =
    Fintype.card J + Fintype.card (P.Extra K) := Fintype.card_sum

end DSA.Hardness.Prefix
