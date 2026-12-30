/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeMeasure

@[expose] public section

/-!
# Lower bound for every comparison retaining the specified individual addresses
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Comp
variable {d : Data p m n c} {H Z : ℝ} {ρ : Type} [Fintype ρ] (C : Comp d H Z ρ)

def Fixed := ∀ i ∉ small p d.instanceOf, C.address i = d.fixed i

def crossing := univ.filter fun r => 0 < C.amount true (some r) ∧ C.start r < 1

theorem crossing_le : C.crossing.card ≤ p.M := by
  let f := fun r => ⌊C.start r/(p.W:ℝ)⌋₊
  have hw := Scale.w_pos p
  have hh : (p.M:ℝ)*p.W = 1 := by
    have := p.count
    unfold Params.W
    push_cast
    field_simp
  have bound (r : ρ) (hr : r ∈ C.crossing) : f r ∈ range p.M := by
    apply mem_range.mpr
    apply Nat.floor_lt (div_nonneg (C.valid r).1 hw.le) |>.mpr
    rw [div_lt_iff₀ hw,hh]
    exact (mem_filter.mp hr).2.2
  have step (r s : ρ) (h : C.start r + C.width r ≤ C.start s) : f r < f s := by
    apply Nat.le_floor
    rw [Nat.cast_succ,le_div_iff₀ hw]
    have hl := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (C.valid r).1 hw.le))
    unfold f
    linarith [C.wide r]
  apply le_trans _ (card_range p.M).le
  apply card_le_card_of_injOn f bound
  intro r hr s hs he
  by_contra hn
  rcases C.apart r s hn _ (C.live (mem_filter.mp hr).2.1) (C.live (mem_filter.mp hs).2.1) with h|h
  · exact (step _ _ h).ne he
  · exact (step _ _ h).ne he.symm

theorem fixed_point (h : C.Fixed) (x : ℝ) :
    C.density true x + C.density false x + C.occupied true x ≤
    2 + ∑ r ∈ C.crossing, C.lane true (C.threshold r) x := by
  have hs : 0 ≤ ∑ r ∈ C.crossing, C.lane true (C.threshold r) x :=
    sum_nonneg fun _ _ => C.lane_nonneg _ _ _
  have hu := C.density_le true x
  have hv := C.density_le false x
  have hw := C.occupied_le true x
  by_cases hn : 1 < C.density true x + C.density false x
  · by_cases hi : 0 < C.occupied true x
    · obtain ⟨i,hi,_⟩ := C.initial hi
      have he (u : Bool) : C.address (i,u,none) = i.val*(d.h:ℝ) := by
        rw [h _ (d.front_big i u)]
        simp [Data.fixed]
      have hj : C.front false i x := by
        unfold front at hi ⊢
        rw [he true] at hi
        rw [he false]
        exact hi
      obtain ⟨r,hr,hp,hl,hr'⟩ := C.excess hn hi hj
      have hm : r ∈ C.crossing := mem_filter.mpr
        ⟨mem_univ _,hp,hr.1.trans_lt (C.inside (he true) hi)⟩
      have hh := single_le_sum (f := fun s => C.lane true (C.threshold s) x)
        (fun _ _ => C.lane_nonneg _ _ _) hm
      have hk : C.lane true (C.threshold r) x = 1 := by
        rw [le_antisymm hr' hl,lane,ite_eq_left hi]
      linarith
    · linarith
  · linarith

theorem fixed_lower (h : C.Fixed) : 3/2 - (p.a:ℝ)/2 ≤ H+Z := by
  have hh := Area.mono (S := C.cuts) (H := H) (fun x _ _ => C.fixed_point h x)
  rw [Area.add,Area.add,Area.add,C.area_const,C.area_occupied,Area.sum] at hh
  simp only [C.area_lane,sum_const,nsmul_eq_mul] at hh
  have hc : (C.crossing.card:ℝ) ≤ p.M := by exact_mod_cast C.crossing_le
  linarith [mul_le_mul_of_nonneg_right hc d.hp.le,d.thin,C.area_density true,C.area_density false]

end Comp
end
end DSA.Batch.Change.Fronts
