/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridScale
public import DSA.Hardness.ThreePaddingRepeat

@[expose] public section

/-!
## Choosing the side and padding a formula for the logarithmic grids

The smallest eligible side uses at most 126 rows per input clause.
Two clauses attain this bound. For larger sides the preceding
candidate is within a factor of six.
-/

namespace DSA.Hardness.Triples.GridPadding
open Finset

theorem exists_side (M : ℕ) : ∃ d : ℕ, 21*M ≤ d^2*(3^d+1) := by
  refine ⟨21*M+1,?_⟩
  have ht := Nat.le_mul_of_pos_right (21*M+1) (Nat.succ_pos (21*M))
  rw [sq]
  exact ((Nat.le_succ _).trans ht).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

def side (M : ℕ) := Nat.find (exists_side M)
def extra (M : ℕ) := (side M)^2*(3^side M+1) - 21*M
abbrev rows (M : ℕ) := 21*M + extra M
def bits (M : ℕ) := Nat.clog 2 (rows M)
def smallPeak (M : ℕ) := 4*(2*(side M)^2)*(42*3^side M)
def largePeak (M : ℕ) := 4*(2*(side M)^2)*(420*bits M*3^side M)

variable {M V b : ℕ} {β : ℝ} {F : Formula M V}

theorem side_le_iff (M d : ℕ) : side M ≤ d ↔ 21*M ≤ d^2*(3^d+1) := by
  refine ⟨fun h => (Nat.find_spec (exists_side M)).trans ?_,Nat.find_min' (exists_side M)⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _)
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 3) h) _)

theorem side_ge (hM : 0 < M) : 2 ≤ side M := by
  by_contra! h
  have := (side_le_iff M 1).mp (by omega)
  omega

theorem rows_eq (M : ℕ) : rows M = (side M)^2*(3^side M+1) :=
  Nat.add_sub_of_le ((side_le_iff M _).mp le_rfl)

theorem scale (hM : 0 < M) : Grid.Scale (rows M) (side M) (bits M) := by
  refine ⟨side_ge hM,?_,rfl⟩
  rw [rows_eq,Nat.mul_comm 2,Nat.mul_assoc,Grid.Scale.twice]

theorem row_bounds (hM : 0 < M) : 21*M ≤ rows M ∧ rows M ≤ 126*M := by
  rw [rows_eq]
  refine ⟨(side_le_iff M _).mp le_rfl,?_⟩
  have low := side_ge hM
  have prev := mt (side_le_iff M (side M-1)).mpr (by omega)
  rcases Nat.exists_eq_succ_of_ne_zero (show side M ≠ 0 by omega) with ⟨k,hk⟩
  rw [hk,Nat.succ_sub_one] at prev
  rw [hk] at low ⊢
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk'
  · norm_num
    omega
  · norm_num at prev ⊢
    omega
  · have step : (k+1)^2 ≤ 2*k^2 := by nlinarith
    calc
      _ ≤ 2*k^2*(3*(3^k+1)) := Nat.mul_le_mul step (by rw [pow_succ]; omega)
      _ = 6*(k^2*(3^k+1)) := by ring
      _ ≤ _ := by omega

theorem size (M : ℕ) : 6*M+extra M ≤ rows M := by unfold rows; omega

theorem small_peak_bounds (hM : 0 < M) :
    3528*M ≤ smallPeak M ∧ smallPeak M ≤ 42336*M := by
  obtain ⟨hl,hu⟩ := (scale hM).small_peak
  have := row_bounds hM
  unfold smallPeak
  omega

theorem large_peak_bounds (hM : 0 < M) :
    35280*M*bits M ≤ largePeak M ∧ largePeak M ≤ 423360*M*bits M := by
  obtain ⟨hl,hu⟩ := (scale hM).large_peak
  have := Nat.mul_le_mul_right (bits M) (row_bounds hM).1
  have := Nat.mul_le_mul_right (bits M) (row_bounds hM).2
  unfold largePeak
  simp only [Nat.mul_assoc] at *
  omega

theorem source (F : Formula M V) (hb : F.Bounded b) :
    Source F b (values (extra M) F) (witnesses (extra M) F) :=
  canonical_source (extra M) F hb

theorem lists (F : Formula M V) : Lists (values (extra M) F) (witnesses (extra M) F) :=
  canonical_lists (extra M) F

theorem cover (F : Formula M V) : ∃ w : Fin (rows M) → ℕ, (∀ i, w i ≤ 2) ∧
    ∀ g x, (∑ i, if values (extra M) F g i = x then w i else 0) = 2 :=
  padded_cover (extra M) F

theorem perfect {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ B : Finset (Fin (rows M)), (∀ g, Set.InjOn (values (extra M) F g) ↑B) ∧
      B.card = 6*M+extra M :=
  padded_perfect (extra M) F ha

theorem deficit (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (B : Finset (Fin (rows M))) (hi : ∀ g, Set.InjOn (values (extra M) F g) ↑B) :
    fraction β 126 b * rows M ≤ ((6*M+extra M - B.card : ℕ) : ℝ) :=
  (source F hb).deficit (by decide : 0 < 126) (row_bounds hM).2 hβ bad B hi

/-- A single repetition factor covers every nonempty input with
the specified occurrence bound and gap promise. -/
noncomputable def repeats (β : ℝ) (b : ℕ) : ℕ :=
  let t := Nat.sqrt (⌈150 / fraction β 126 b⌉₊ - 1)
  t^2*(3^t+1)/21 + 1

theorem repeats_pos (β : ℝ) (b : ℕ) : 0 < repeats β b := Nat.succ_pos _

theorem repeats_large (hM : 0 < M) (hβ : 0 < β) (b : ℕ) :
    150 ≤ fraction β 126 b * (side (repeats β b * M) : ℝ)^2 := by
  let t := Nat.sqrt (⌈150 / fraction β 126 b⌉₊ - 1)
  have lower : t < side (repeats β b * M) := by
    by_contra! h
    have le := (side_le_iff _ _).mp h
    have := (Nat.mul_le_mul_left 21 (Nat.le_mul_of_pos_right (repeats β b) hM)).trans le
    change 21*(t^2*(3^t+1)/21+1) ≤ t^2*(3^t+1) at this
    omega
  have hg := fraction_pos hβ (by decide : 0 < 126) b
  have h := Nat.sqrt_lt'.mp lower
  rw [mul_comm,← div_le_iff₀ hg,← Nat.cast_pow]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))

theorem repeated_deficit (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) :
    let n := repeats β b
    ∀ B : Finset (Fin (rows (n*M))),
      (∀ g, Set.InjOn (values (extra (n*M)) (F.replicate n) g) ↑B) →
        fraction β 126 b * rows (n*M) ≤ ((6*(n*M)+extra (n*M) - B.card : ℕ) : ℝ) :=
  deficit (Nat.mul_pos (repeats_pos β b) hM) (Formula.replicate_bounded hb _)
    hβ (Formula.replicate_bad bad _)

end DSA.Hardness.Triples.GridPadding
