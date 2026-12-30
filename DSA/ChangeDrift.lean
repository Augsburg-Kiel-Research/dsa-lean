/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFixed

@[expose] public section

/-!
# Necessary change of indices

The set measured by D has constant membership on every elementary
segment of the finite endpoint grid, including its left endpoint.
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Comp
variable {d : Data p m n c} {H Z : ℝ} {ρ : Type} [Fintype ρ] (C : Comp d H Z ρ)

def Rise (t : ℕ) (x : ℝ) :=
  ∃ i j, C.front true i x ∧ C.front false j x ∧ i.val+t < j.val

def mark (t : ℕ) (x : ℝ) : ℝ := if C.Rise t x then 1 else 0
def D (t : ℕ) := Area.area C.cuts H (C.mark t)

def band (r : ρ) (t : ℕ) :=
  univ.filter fun i : Fin m => i ≤ C.threshold r ∧ (C.threshold r).val ≤ i.val+t

theorem band_count (r : ρ) (t : ℕ) : (C.band r t).card ≤ t+1 := by
  apply le_trans _ (card_range (t+1)).le
  apply card_le_card_of_injOn (fun i : Fin m => (C.threshold r).val-i.val)
  · intro i hi
    have hh := (mem_filter.mp hi).2
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj he
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    dsimp at he; omega

def covered (t : ℕ) (x : ℝ) :=
  ∑ r ∈ present C.windows (slot m true), ∑ i ∈ C.band r t, C.lane true i x

theorem area_covered (t : ℕ) :
    Area.area C.cuts H (C.covered t) ≤ H*((t:ℝ)+1)/c := by
  unfold covered
  rw [Area.sum]
  let R := present C.windows (slot m true)
  calc
    _ ≤ R.card * (((t:ℝ)+1)*d.h) := by
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro r _
      rw [Area.sum]
      simp only [C.area_lane,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.band_count r t) d.hp.le
    _ ≤ H*((t:ℝ)+1)/c := by
      have hh : (R.card:ℝ)*p.W ≤ H := C.simultaneous (Scale.w_pos p) _
      rw [← d.block] at hh
      rw [le_div_iff₀ (Nat.cast_pos.mpr d.cp)]
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (t:ℝ)+1 by positivity)]

theorem drift_point (t : ℕ) (x : ℝ) :
    C.density true x + C.density false x + C.occupied true x + C.occupied false x ≤
    3 + C.mark t x + C.covered t x := by
  have hc : 0 ≤ C.covered t x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => C.lane_nonneg _ _ _
  have hm : 0 ≤ C.mark t x := by unfold mark; split <;> norm_num
  have hu := C.density_le true x
  have hv := C.density_le false x
  have hw := C.occupied_le true x
  have hz := C.occupied_le false x
  by_cases hn : 1 < C.density true x + C.density false x
  · by_cases hi : 0 < C.occupied true x
    · by_cases hj : 0 < C.occupied false x
      · obtain ⟨i,hi,_⟩ := C.initial hi
        obtain ⟨j,hj,_⟩ := C.initial hj
        obtain ⟨r,hr,hp,hl,hr'⟩ := C.excess hn hi hj
        by_cases hh : i.val+t < j.val
        · have he : C.mark t x = 1 := ite_eq_left (show C.Rise t x from ⟨i,j,hi,hj,hh⟩)
          linarith
        · have hir : i ∈ C.band r t := mem_filter.mpr ⟨mem_univ _,hl,by omega⟩
          have hr : r ∈ present C.windows (slot m true) := mem_filter.mpr ⟨mem_univ _,C.live hp⟩
          have hcov : C.lane true i x ≤ C.covered t x :=
            le_trans (single_le_sum (f := fun i => C.lane true i x)
              (fun _ _ => C.lane_nonneg _ _ _) hir) (single_le_sum
                (f := fun r => ∑ i ∈ C.band r t, C.lane true i x)
                (fun _ _ => sum_nonneg fun _ _ => C.lane_nonneg _ _ _) hr)
          rw [lane,ite_eq_left hi] at hcov
          linarith
      · linarith
    · linarith
  · linarith

theorem drift (t : ℕ) :
    1-3*(H-1)-2*Z-H*((t:ℝ)+1)/c ≤ C.D t := by
  have hh := Area.mono (S := C.cuts) (H := H) (fun x _ _ => C.drift_point t x)
  rw [Area.add,Area.add,Area.add,Area.add,Area.add,C.area_const,
    C.area_occupied,C.area_occupied] at hh
  unfold D
  linarith [C.area_density true,C.area_density false,C.area_covered t]

theorem drift_cost {γ : ℝ} (h : H + Z ≤ 1 + γ) (t : ℕ) :
    1-3*γ-(1+γ)*((t:ℝ)+1)/c ≤ C.D t := by
  apply le_trans _ (C.drift t)
  have hc := C.cost
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show H ≤ 1+γ by linarith)
      (show 0 ≤ (t:ℝ)+1 by positivity)) (Nat.cast_nonneg (α := ℝ) c)
  linarith

end Comp
end
end DSA.Batch.Change.Fronts
