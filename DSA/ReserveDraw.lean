/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTests
public import DSA.ReserveRows
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite coupled grid draws

One uniform integer suffices for all thresholds in a row at a stop.
The sample size is a common multiple of twice each tail weight, so
counting successes gives the exact tail and point probabilities.
The draw is used in the comparison proof only.
-/

@[expose] public section

namespace DSA.Reserve.Draw

open Finset

variable {D : ℕ}

def size (u : Fin D) := (D - u.val) * ((D - u.val) + 1)

def samples (D : ℕ) := ∏ u : Fin D, size u

theorem size_pos (u : Fin D) : 0 < size u :=
  Nat.mul_pos (Nat.sub_pos_of_lt u.isLt) (Nat.succ_pos _)

theorem samples_pos (D : ℕ) : 0 < samples D :=
  prod_pos fun u _ => size_pos u

instance (D : ℕ) : Nonempty (Fin (samples D)) := ⟨⟨0,samples_pos D⟩⟩

theorem size_anti : Antitone (@size D) := by
  intro u v huv
  have h : D - v.val ≤ D - u.val := Nat.sub_le_sub_left huv D
  exact Nat.mul_le_mul h (Nat.succ_le_succ h)

def choices (z : Fin (samples D)) (u : Fin D) : Finset (Fin D) :=
  univ.filter fun q => z.val * size u < samples D * size q

theorem self_mem (z : Fin (samples D)) (u : Fin D) : u ∈ choices z u :=
  mem_filter.mpr ⟨mem_univ _, Nat.mul_lt_mul_of_pos_right z.isLt (size_pos _)⟩

def draw (z : Fin (samples D)) (u : Fin D) : Fin D :=
  (choices z u).max' ⟨u,self_mem z u⟩

theorem tail_iff (z : Fin (samples D)) (u q : Fin D) :
    q ≤ draw z u ↔ z.val * size u < samples D * size q := by
  constructor
  · intro h
    have hm : draw z u ∈ choices z u := max'_mem _ _
    exact (mem_filter.mp hm).2.trans_le (Nat.mul_le_mul_left _ (size_anti h))
  · intro h
    exact le_max' (choices z u) q (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem eligible (z : Fin (samples D)) (u : Fin D) : u ≤ draw z u :=
  le_max' _ _ (self_mem z u)

/-- Coupling by the same uniform integer preserves the order of thresholds. -/
theorem monotone (z : Fin (samples D)) : Monotone (draw z) := by
  intro u v huv
  rw [tail_iff]
  exact (Nat.mul_le_mul_left _ (size_anti huv)).trans_lt ((tail_iff z u _).mp le_rfl)

theorem count_initial {n k : ℕ} (h : k ≤ n) :
    (univ.filter fun z : Fin n => z.val < k).card = k := by
  rcases h.eq_or_lt with rfl | hlt
  · simp
  · let t : Fin n := ⟨k,hlt⟩
    have eq : (univ.filter fun z : Fin n => z.val < k) = Iio t := by
      ext z
      simp [Fin.lt_def, t]
    rw [eq, Fin.card_Iio]

theorem tail_count {u q : Fin D} (hu : u ≤ q) :
    (univ.filter fun z => q ≤ draw z u).card * size u = samples D * size q := by
  obtain ⟨n,hn⟩ : size u ∣ samples D := dvd_prod_of_mem _ (mem_univ u)
  have he (z : Fin (samples D)) : q ≤ draw z u ↔ z.val < n * size q := by
    rw [tail_iff, congrArg (fun x => x * size q) hn]
    rw [show size u * n * size q = n * size q * size u by ring]
    exact Nat.mul_lt_mul_right (size_pos u)
  have hn' : n * size q ≤ samples D := by
    rw [hn, Nat.mul_comm (size u)]
    exact Nat.mul_le_mul_left n (size_anti hu)
  simp_rw [he]
  rw [count_initial hn', hn]
  ring

theorem point_count {u q : Fin D} (hu : u ≤ q) :
    (univ.filter fun z => draw z u = q).card * size u =
      samples D * (2 * (D - q.val)) := by
  have h := tail_count hu
  by_cases hlast : q.val+1 = D
  · have eq (z : Fin (samples D)) : draw z u = q ↔ q ≤ draw z u := by
      rw [Fin.ext_iff, Fin.le_def]
      omega
    simp_rw [eq]
    rw [h, size, show D - q.val = 1 by omega]
  · let v : Fin D := ⟨q.val+1,by omega⟩
    have hq : q < v := Fin.lt_def.mpr (Nat.lt_succ_self _)
    have h' := tail_count (hu.trans hq.le)
    let s := univ.filter fun z => q ≤ draw z u
    have eq : s.filter (fun z => draw z u = q) = univ.filter fun z => draw z u = q := by
      ext z
      simp [s]
      exact fun he => he.ge
    have eq' : s.filter (fun z => ¬ draw z u = q) = univ.filter fun z => v ≤ draw z u := by
      ext z
      simp only [s, v, mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.le_def]
      omega
    have hp := card_filter_add_card_filter_not (s := s) (fun z => draw z u = q)
    rw [eq,eq'] at hp
    have hm := congrArg (fun k => k * size u) hp
    dsimp only [s] at hm
    rw [Nat.add_mul, h, h'] at hm
    have hw : size q = 2 * (D - q.val) + size v := by
      unfold size
      rw [show D - q.val = D - v.val + 1 by dsimp [v]; omega]
      ring
    rw [hw, Nat.mul_add] at hm
    exact Nat.add_right_cancel hm

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem indicator (p : Fin (samples D) → Prop) [DecidablePred p] :
    Fixing.mean (fun z => if p z then (1 : K) else 0) =
      ((univ.filter p).card : K) / (samples D : K) := by
  rw [Fixing.mean, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Fintype.card_fin]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem weight_eq (u : Fin D) : weight (K := K) u = (size u : K) / 2 := by
  simp [weight, levels, size]

/-- Probability of the virtual survival test, before a fresh draw. -/
theorem tail_mean {u q : Fin D} (hu : u ≤ q) :
    Fixing.mean (fun z => if q ≤ draw z u then (1 : K) else 0) = weight q / weight u := by
  have hn := Nat.cast_pos (α := K) |>.mpr (samples_pos D)
  have hp := Nat.cast_pos (α := K) |>.mpr (size_pos u)
  rw [indicator, weight_eq, weight_eq]
  have h : ((univ.filter fun z => q ≤ draw z u).card : K) * (size u : K) =
      (samples D : K) * size q := by exact_mod_cast tail_count hu
  field_simp
  linarith

/-- Probability of drawing the index of a specified band. -/
theorem point_mean {u q : Fin D} (hu : u ≤ q) :
    Fixing.mean (fun z => if draw z u = q then (1 : K) else 0) = levels q / weight u := by
  have hn := Nat.cast_pos (α := K) |>.mpr (samples_pos D)
  have hp := Nat.cast_pos (α := K) |>.mpr (size_pos u)
  rw [indicator, weight_eq]
  have h : ((univ.filter fun z => draw z u = q).card : K) * (size u : K) =
      (samples D : K) * (2 * levels q) := by unfold levels; exact_mod_cast point_count hu
  field_simp
  linarith

theorem point_le (u q : Fin D) :
    Fixing.mean (fun z => if draw z u = q then (1 : K) else 0) ≤ rate u := by
  rcases le_or_gt u q with h | h
  · rw [point_mean h]
    apply (div_le_div_of_nonneg_right (levels_anti h) (weight_pos u).le).trans
    have hr := rate_weight (K := K) u 1
    rw [mul_one, ← mul_div_assoc, mul_one] at hr
    exact hr.ge
  · have hne (z : Fin (samples D)) : draw z u ≠ q := (h.trans_le (eligible z u)).ne'
    simpa [Fixing.mean, hne] using (rate_pos (K := K) u).le

/-- Disjoint forbidden bands give a single possible index for each fixed
height. A row therefore contributes with probability at most its rate. -/
theorem band_le (u : Fin D) (band : Fin D → Prop) [DecidablePred band]
    (hone : ∀ i j, band i → band j → i = j) :
    Fixing.mean (fun z => if band (draw z u) then (1 : K) else 0) ≤ rate u := by
  by_cases h : ∃ q, band q
  · obtain ⟨q,hq⟩ := h
    have he (z : Fin (samples D)) : band (draw z u) ↔ draw z u = q :=
      ⟨fun hz => hone _ _ hz hq, fun he => he.symm ▸ hq⟩
    simp_rw [he]
    exact point_le u q
  · push Not at h
    simpa [Fixing.mean, h] using (rate_pos (K := K) u).le

end DSA.Reserve.Draw
