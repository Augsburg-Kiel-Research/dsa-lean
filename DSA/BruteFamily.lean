/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatBounds
public import DSA.SearchSize
public import DSA.Bounds

@[expose] public section

namespace DSA.Brute
open Machine

/-! The common-slot family. Factoring two powers of the grid
refinement out of the denominator makes the floor in the request
count exact. Each request gets an integer block of 8S fine cells. -/

open Parameters Reserve.Scales

def countJobs (D : ℕ) :=
  let S := base D
  Parameters.rows S * S^5 * (2*S^49)^(D-1) * S^98

def width (D : ℕ) := 8*base D

variable {D n : ℕ}

theorem count_exact (hd : 1024 ≤ D) :
    countJobs D * width D = Parameters.count (base D) (D+1) := by
  unfold countJobs width Parameters.count
  rw [show D+1 = D-1+2 by omega,pow_add]
  ring

theorem positive (hd : 1024 ≤ D) : 0 < countJobs D := by
  have hh := Trial.scale_pos_base hd
  unfold countJobs Parameters.rows
  positivity

theorem active (hd : 1024 ≤ D) : countJobs D ≤ Trial.activeBound D := by
  have hn := Trial.scale_pos_base hd
  have h1 : countJobs D ≤ Parameters.count (base D) (D+1) :=
    (Nat.le_mul_of_pos_right _ (show 0 < width D from Nat.mul_pos (by decide) hn)).trans_eq
      (count_exact hd)
  have h2 : Parameters.count (base D) (D+1) ≤ precision D (base D) := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (destinations_pos _ _))
    exact Nat.le_mul_of_pos_left _ (by positivity)
  exact (h1.trans h2).trans ((Nat.le_self_pow (by decide : 40 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))

def family (n : ℕ) : Instance (Fin n) where
  start i := (i.val:ℚ)+1
  stop i := 2*(n:ℚ)+(i.val:ℚ)+1
  height _ := 1
  valid i := by
    have hh : (i.val:ℚ) < n := by exact_mod_cast i.isLt
    linarith [Nat.cast_nonneg (α := ℚ) i.val]
  pos _ := zero_lt_one

theorem common (i : Fin n) : (family n).Active i n := by
  have h : (i.val:ℚ)+1 ≤ n := by exact_mod_cast i.isLt
  constructor
  · exact h
  simp only [family]
  linarith [Nat.cast_nonneg (α := ℚ) n,Nat.cast_nonneg (α := ℚ) i.val]

theorem meet (i j : Fin n) : (family n).Meet i j :=
  (family n).meet_of_active (common i) (common j)

theorem peak (n : ℕ) : (family n).peak = n := by
  apply le_antisymm
  · apply Instance.peak_le
    intro t
    have h := Finset.card_le_univ ((family n).live t)
    rw [Fintype.card_fin] at h
    rw [Instance.load]
    simp only [show (family n).height = fun _ => 1 from rfl,Finset.sum_const,nsmul_eq_mul,
      mul_one,Nat.cast_le]
    exact h
  have he : (family n).live n = Finset.univ :=
    Finset.eq_univ_of_forall (fun i => (family n).mem_live.mpr (common i))
  refine le_trans ?_ ((family n).load_le_peak n)
  rw [Instance.load,he]
  simp [family]

theorem optimal (n : ℕ) : (family n).Optimal (fun i => (i.val:ℝ)) n := by
  refine ⟨⟨Nat.cast_nonneg _,fun _ => Nat.cast_nonneg _,?_,?_⟩,?_⟩
  · intro i
    simp only [family,Rat.cast_one]
    exact_mod_cast i.isLt
  · intro i j hn _
    simp only [family,Rat.cast_one]
    rcases lt_or_gt_of_ne (mt Fin.ext hn) with h|h
    · left; exact_mod_cast h
    right; exact_mod_cast h
  rintro T ⟨x,hx⟩
  have hh := hx.peak_le
  rwa [peak,Rat.cast_natCast] at hh

theorem trial (hd : 1024 ≤ D) : Trial (family (countJobs D)) D (countJobs D) :=
  ⟨hd,Nat.cast_pos.mpr (positive hd),(peak _).le⟩

theorem scale_bound (hd : 1024 ≤ D) :
    scale D (countJobs D) ≤ 2*(countJobs D:ℚ) := by
  have h1 : (1024:ℚ) ≤ D := by exact_mod_cast hd
  have hh : 1/(D:ℚ) ≤ 1/1024 :=
    one_div_le_one_div_of_le (by norm_num) h1
  have hs : enlargement D ≤ 1+4/1024 := by
    unfold enlargement
    linarith [error_le hd]
  have hr : Rounding.ratio D ≤ 1+1/1024 := by unfold Rounding.ratio; linarith
  exact mul_le_mul_of_nonneg_right ((mul_le_mul hs hr
    (zero_le_one.trans (Rounding.ratio_ge D)) (by norm_num)).trans (by norm_num)) (Nat.cast_nonneg _)

theorem band_eq (hd : 1024 ≤ D) :
    band (base D) (D+1) = 1/(4*(countJobs D:ℚ)) := by
  have hn : (0:ℚ) < countJobs D := Nat.cast_pos.mpr (positive hd)
  have hs : (0:ℚ) < base D := Nat.cast_pos.mpr (Trial.scale_pos_base hd)
  rw [band,w,← count_exact hd,width,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

theorem rounded_low (hd : 1024 ≤ D) (i : Fin (countJobs D)) :
    band (base D) (D+1) ≤ (trial hd).rounded.height i := by
  apply le_trans _ ((trial hd).nominal_bounds i).1
  rw [band_eq hd]
  exact one_div_le_one_div_of_le (trial hd).scale_pos
    ((scale_bound hd).trans (by linarith [Nat.cast_nonneg (α := ℚ) (countJobs D)]))

theorem rounded_high (hd : 1024 ≤ D) (i : Fin (countJobs D)) :
    (trial hd).rounded.height i ≤ 1 / (countJobs D : ℚ) :=
  (le_mul_of_one_le_left ((trial hd).rounded.pos i).le (enlargement_ge D)).trans
    ((trial hd).envelope_le i)

theorem no_tiny (hd : 1024 ≤ D) (i : Fin (countJobs D)) :
    tau D ^ 40 < (trial hd).rounded.height i :=
  lt_of_eq_of_lt (by simp [tiny,tinyDen,tau] : tau D ^ 40 = tiny D)
    (((Trial.tiny_box hd).trans_lt (Trial.box_band hd)).trans_le (rounded_low hd i))

end DSA.Brute
