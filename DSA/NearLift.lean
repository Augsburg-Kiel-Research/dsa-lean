/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.NearRank

@[expose] public section

/-!
# Comparing packings before and after the reduction in precision

The only order used in the forward comparison is the order of the
given real bottoms. Counting strict predecessors suffices, even at ties.
-/
namespace DSA.Near
open Machine Machine.Boxing Box.Sharp

variable {n d : ℕ} {X Y : Instance (Fin n)} {δ H : ℝ} {y : Fin n → ℝ}

/-- Raising every request by one unit per strict predecessor costs
at most n units overall. -/
theorem perturb (h : X.Fits y H) (hδ : 0 < δ)
    (hm : ∀ i j, Y.Meet i j → X.Meet i j)
    (hb : ∀ i, δ * Y.height i ≤ X.height i + δ) :
    Y.Feasible ((H+n*δ)/δ) := by
  let z := fun i => y i + (rank y i : ℝ)*δ
  have move (i : Fin n) (u : ℝ) (hu : y i + X.height i ≤ u)
      (k : ℕ) (hk : rank y i < k) :
      z i / δ + Y.height i ≤ (u+k*δ)/δ := by
    have hg : (rank y i : ℝ) + 1 ≤ k := by exact_mod_cast hk
    have hw := mul_le_mul_of_nonneg_right hg hδ.le
    unfold z
    field_simp
    linarith [hb i]
  have htop (i : Fin n) : rank y i < n := by simpa using rank_lt y i
  have hpair (i j : Fin n) (hu : y i + X.height i ≤ y j) :
      z i / δ + Y.height i ≤ z j / δ :=
    move _ _ hu _ ((rank_strict y).mpr ((lt_add_of_pos_right _ (X.height_pos i)).trans_le hu))
  have hz (i : Fin n) : 0 ≤ z i := add_nonneg (h.bottom i) (by positivity)
  have := h.nonneg
  exact ⟨fun i => z i / δ,by positivity,fun i => div_nonneg (hz i) hδ.le,
    fun i => move i _ (h.top i) _ (htop i),fun i j hn hmeet =>
      (h.sep i j hn (hm i j hmeet)).imp (hpair i j) (hpair j i)⟩

theorem compact_comparison (d : ℕ) (h : X.Fits y H) :
    (compact X d).Feasible ((H+n*(step X d:ℝ))/step X d) :=
  perturb h (by exact_mod_cast step_pos X d) (fun i j => (compact_meet X d i j).mp)
    (fun i => by exact_mod_cast (size_sandwich X d i).2)

theorem restore {C : ℝ} (h : (compact X d).Fits y C) :
    X.Fits (fun i => (step X d : ℝ) * y i) ((step X d : ℝ)*C) :=
  h.dilate (by exact_mod_cast (step_pos X d).le)
    (fun i j => (compact_meet X d i j).mpr) (fun i => by exact_mod_cast (size_sandwich X d i).1)

theorem step_error {ε : ℚ} (he : 0 < ε) (hd : 1/ε ≤ d) (h : X.Fits y H) :
    (n:ℝ)*step X d ≤ (ε:ℝ)/8*H := by
  have he' : (0:ℝ) < ε := by exact_mod_cast he
  by_cases hn : n = 0
  · subst n
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) h.nonneg
  let : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  have hm : (tallest (rows X) : ℝ) ≤ H :=
    (show (tallest (rows X):ℝ) ≤ X.peak by exact_mod_cast tallest_le_peak X).trans h.peak_le
  have hm' := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (ε:ℝ)/8)
  apply le_trans _ hm'
  exact_mod_cast error_bound (Nat.pos_of_ne_zero hn) (tallest_pos X) he hd

theorem restore_approx {ε : ℚ} (he : 0 < ε) (he' : ε ≤ 1) (hd : 1/ε ≤ d)
    {C : ℝ} (h : (compact X d).Approx (1+(ε:ℝ)/4) y C) :
    X.Approx (1+ε) (fun i => (step X d : ℝ) * y i) ((step X d : ℝ)*C) := by
  refine ⟨restore h.1,?_⟩
  rintro H ⟨v,hv⟩
  have hp : (0:ℝ) < step X d := by exact_mod_cast step_pos X d
  have ha : (0:ℝ) < ε := by exact_mod_cast he
  have hb : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hc : (1+(ε:ℝ)/4)*(1+(ε:ℝ)/8) ≤ 1+ε := by nlinarith
  calc
    _ ≤ (step X d:ℝ) * ((1+(ε:ℝ)/4) * ((H+n*(step X d:ℝ))/step X d)) :=
      mul_le_mul_of_nonneg_left (h.2 _ (compact_comparison d hv)) hp.le
    _ = (1+(ε:ℝ)/4) * (H + n*(step X d:ℝ)) := by field_simp
    _ ≤ (1+(ε:ℝ)/4) * ((1+(ε:ℝ)/8)*H) :=
      mul_le_mul_of_nonneg_left (by linarith [step_error he hd hv]) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hv.nonneg

end DSA.Near
