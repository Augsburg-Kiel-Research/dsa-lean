/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeOverlap

@[expose] public section

/-!
# Address densities for the two fronts and the two families
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Comp
variable {d : Data p m n c} {H Z : ℝ} {ρ : Type} [Fintype ρ] (C : Comp d H Z ρ)

def density (u : Bool) (x : ℝ) :=
  ∑ r, if C.rect r x then C.amount u (some r) / C.width r else 0

def lane (u : Bool) (i : Fin m) (x : ℝ) : ℝ := if C.front u i x then 1 else 0
def occupied (u : Bool) (x : ℝ) := ∑ i, C.lane u i x

theorem lit {u : Bool} {x : ℝ} (h : 0 < C.density u x) :
    ∃ r, C.rect r x ∧ 0 < C.amount u (some r) ∧ C.density u x = C.amount u (some r)/C.width r := by
  have hh : ∃ r, C.rect r x ∧ 0 < C.amount u (some r) := by
    by_contra hn
    apply h.not_ge
    apply sum_nonpos
    intro r _
    split
    · rename_i h
      exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt (fun hl => hn ⟨r,h,hl⟩))
        (C.width_pos r).le
    · exact le_rfl
  obtain ⟨r,hr,hp⟩ := hh
  refine ⟨r,hr,hp,?_⟩
  unfold density
  rw [sum_eq_single r,ite_eq_left hr]
  · intro s _ hn
    split
    · rename_i hs
      have he : C.amount u (some s) = 0 := by
        apply le_antisymm _ (C.nonneg _ _)
        exact le_of_not_gt fun h' => disjoint hs hr
          (C.apart _ _ hn _ (C.live h') (C.live hp))
      rw [he,zero_div]
    · rfl
  · simp

theorem density_le (u : Bool) (x : ℝ) : C.density u x ≤ 1 := by
  by_cases hh : 0 < C.density u x
  · obtain ⟨r,_,_,he⟩ := C.lit hh
    rw [he]
    exact (div_le_one (C.width_pos r)).mpr (C.room _ _)
  · linarith

theorem initial {u : Bool} {x : ℝ} (h : 0 < C.occupied u x) :
    ∃ i, C.front u i x ∧ C.occupied u x = 1 := by
  have hh : ∃ i, C.front u i x := by
    by_contra hn
    apply h.not_ge
    apply sum_nonpos
    intro i _
    exact (ite_eq_right (show ¬C.front u i x from fun h => hn ⟨i,h⟩)).le
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,hi,?_⟩
  rw [occupied,sum_eq_single i,lane,ite_eq_left hi]
  · intro j _ hn
    have hm : d.instanceOf.Meet (j,u,none) (i,u,none) := by
      have hi' : (i.val:ℚ) < m := by exact_mod_cast i.isLt
      have hj' : (j.val:ℚ) < m := by exact_mod_cast j.isLt
      have hp := Nat.cast_nonneg (α := ℚ) i.val
      have hq := Nat.cast_nonneg (α := ℚ) j.val
      cases u <;> dsimp [Instance.Meet,Data.instanceOf] <;> constructor <;> linarith
    have hne : (j,u,(none : Option (Fin n))) ≠ (i,u,none) := by simp [hn]
    have hs := C.big _ (d.front_big j u) _ (d.front_big i u) hne hm
    exact ite_eq_right (show ¬ C.front u j x from fun h => disjoint h hi hs)
  · simp

theorem occupied_le (u : Bool) (x : ℝ) : C.occupied u x ≤ 1 := by
  by_cases hh : 0 < C.occupied u x
  · obtain ⟨_,_,he⟩ := C.initial hh
    exact he.le
  · linarith

def threshold (r : ρ) : Fin m :=
  if hn : (univ.filter (C.serves true r)).Nonempty then (univ.filter (C.serves true r)).min' hn
  else ⟨0,d.mp⟩

theorem threshold_spec {r : ρ} {i : Fin m} (h : C.serves true r i) :
    C.serves true r (C.threshold r) ∧ C.threshold r ≤ i := by
  have hh : i ∈ univ.filter (C.serves true r) := mem_filter.mpr ⟨mem_univ _,h⟩
  have hn : (univ.filter (C.serves true r)).Nonempty := ⟨i,hh⟩
  rw [threshold,dite_eq_left hn]
  exact ⟨(mem_filter.mp (min'_mem _ hn)).2,min'_le _ _ hh⟩

theorem excess {x : ℝ} (h : 1 < C.density true x + C.density false x)
    {i j : Fin m} (hi : C.front true i x) (hj : C.front false j x) :
    ∃ r, C.rect r x ∧ 0 < C.amount true (some r) ∧ i ≤ C.threshold r ∧ C.threshold r ≤ j := by
  obtain ⟨r,hr,ha,h₁⟩ := C.lit (show 0 < C.density true x by linarith [C.density_le false x])
  obtain ⟨s,hs,hb,h₂⟩ := C.lit (show 0 < C.density false x by linarith [C.density_le true x])
  have he : r = s → C.width r < C.amount true (some r) + C.amount false (some s) := by
    rintro rfl
    rw [h₁,h₂,← add_div,lt_div_iff₀ (C.width_pos r),one_mul] at h
    exact h
  obtain ⟨a,b,ha',hb',hl⟩ := C.overlap hr hs ha hb he
  obtain ⟨ht,hk⟩ := C.threshold_spec ha'
  exact ⟨r,hr,ha,C.left hr hi ht,hk.trans (hl.trans (C.right hs hj hb'))⟩

end Comp
end
end DSA.Batch.Change.Fronts
