/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeDensity

@[expose] public section

/-!
# Integrating densities and lane indicators in a comparison
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Comp
variable {d : Data p m n c} {H Z : ℝ} {ρ : Type} [Fintype ρ] (C : Comp d H Z ρ)

def ends (u : Bool) :=
  univ.biUnion fun i : Fin m => {C.address (i,u,none),C.address (i,u,none)+(d.h:ℝ)}

def cuts :=
  (({0,H} ∪ C.ends true) ∪ C.ends false) ∪ univ.biUnion fun r => {C.start r,C.start r+C.width r}

theorem lane_ends (u : Bool) (i : Fin m) :
    C.address (i,u,none) ∈ C.cuts ∧ C.address (i,u,none)+(d.h:ℝ) ∈ C.cuts := by
  have hh : C.ends u ⊆ C.cuts := by
    cases u <;> unfold cuts <;> grind
  have hm : {C.address (i,u,none),C.address (i,u,none)+(d.h:ℝ)} ⊆ C.ends u :=
    subset_biUnion_of_mem (fun j => {C.address (j,u,none),C.address (j,u,none)+(d.h:ℝ)})
      (mem_univ i)
  exact ⟨hh (hm (mem_insert_self _ _)),hh (hm (mem_insert_of_mem (mem_singleton_self _)))⟩

theorem rect_ends (r : ρ) :
    C.start r ∈ C.cuts ∧ C.start r+C.width r ∈ C.cuts := by
  have hm : {C.start r,C.start r+C.width r} ⊆ C.cuts :=
    (subset_biUnion_of_mem (fun s => {C.start s,C.start s+C.width s}) (mem_univ r)).trans
      subset_union_right
  exact ⟨hm (mem_insert_self _ _),hm (mem_insert_of_mem (mem_singleton_self _))⟩

theorem area_lane (u : Bool) (i : Fin m) : Area.area C.cuts H (C.lane u i) = d.h := by
  obtain ⟨hl,hu⟩ := C.lane_ends u i
  have hh := C.bounds _ (d.front_big i u)
  exact (Area.band hl hu hh.1 d.hp.le hh.2 1).trans (mul_one _)

theorem area_occupied (u : Bool) : Area.area C.cuts H (C.occupied u) = 1 := by
  unfold occupied
  rw [Area.sum]
  simp [C.area_lane,d.full]

theorem area_density (u : Bool) : 1-Z ≤ Area.area C.cuts H (C.density u) := by
  apply (C.assigned u).trans
  unfold density
  rw [Area.sum]
  apply sum_le_sum
  intro r _
  obtain ⟨hl,hu⟩ := C.rect_ends r
  have hh := C.valid r
  exact le_of_eq ((Area.band hl hu hh.1 (C.width_pos r).le hh.2 (C.amount u (some r)/C.width r)).trans
    (mul_div_cancel₀ _ (C.width_pos r).ne')).symm

theorem area_const (u : ℝ) : Area.area C.cuts H (fun _ => u) = H*u :=
  Area.constant (by simp [cuts]) (by simp [cuts]) (by linarith [C.height]) u

theorem lane_nonneg (u : Bool) (i : Fin m) (x : ℝ) : 0 ≤ C.lane u i x := by
  unfold lane
  split <;> norm_num

theorem inside {i : Fin m} {u : Bool} (h : C.address (i,u,none) = i.val*(d.h:ℝ))
    {x : ℝ} (hi : C.front u i x) : x < 1 := by
  have hh : (i.val:ℝ)+1 ≤ m := by exact_mod_cast i.isLt
  have hl := hi.2
  rw [h] at hl
  linarith [mul_le_mul_of_nonneg_right hh d.hp.le,d.full]

end Comp
end
end DSA.Batch.Change.Fronts
