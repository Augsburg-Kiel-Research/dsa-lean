/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeDrift
public import DSA.ChangeUpper

@[expose] public section

/-!
# The two-front obstruction and the amount that has to move
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Comp
variable {d : Data p m n c} {H Z : ℝ} {ρ : Type} [Fintype ρ] (C : Comp d H Z ρ)

def changed (u : Bool) :=
  univ.filter fun i : Fin m => C.address (i,u,none) ≠ d.fixed (i,u,none)

theorem moved :
    C.D 0 ≤ (C.changed true).card*(d.h:ℝ) + (C.changed false).card*(d.h:ℝ) := by
  let V := C.changed true ∪ C.changed false
  have hh (x : ℝ) : C.mark 0 x ≤ ∑ i ∈ V, C.lane true i x := by
    unfold mark
    split
    · rename_i h
      obtain ⟨i,j,hi,hj,hl⟩ := h
      have hm : i ∈ V := by
        by_contra hn
        have h₁ : C.address (i,true,none) = d.fixed (i,true,none) := by
          exact by_contra fun h => hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        have h₃ : C.address (i,false,none) = d.fixed (i,false,none) := by
          exact by_contra fun h => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
        have hif : C.front false i x := by
          unfold front at hi ⊢
          rw [h₁] at hi
          rw [h₃]
          exact hi
        have hne : (i,false,(none : Option (Fin n))) ≠ (j,false,none) :=
          fun he => (show i ≠ j by omega) (congrArg Prod.fst he)
        have hme : d.instanceOf.Meet (i,false,none) (j,false,none) := by
          have hi' : (i.val:ℚ) < m := by exact_mod_cast i.isLt
          have hj' : (j.val:ℚ) < m := by exact_mod_cast j.isLt
          dsimp [Instance.Meet,Data.instanceOf]
          constructor <;> linarith
        exact disjoint hif hj (C.big _ (d.front_big i false) _ (d.front_big j false) hne hme)
      have := single_le_sum (f := fun i => C.lane true i x) (fun _ _ => C.lane_nonneg _ _ _) hm
      rwa [lane,ite_eq_left hi] at this
    · exact sum_nonneg fun _ _ => C.lane_nonneg _ _ _
  apply le_trans (Area.mono (S := C.cuts) (H := H) (fun x _ _ => hh x))
  rw [Area.sum]
  simp only [C.area_lane,sum_const,nsmul_eq_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le _ _) d.hp.le

end Comp

theorem twofronts {s b : ℕ} (q : Scale p s b) :
    ∃ d : Data p (lanes p) (copies p) (count p), d.h = height p ∧ (d.h:ℝ) ≤ q.v ∧
      Queue.Compatible d.instanceOf (fun i => i.2.2.isSome) ∧ d.instanceOf.peak = 1 ∧
      d.instanceOf.Optimal d.fixed 1 ∧ Single d.instanceOf d.fixed univ (small p d.instanceOf) 1 ∧
      benchmark p d.instanceOf ≤ 1 + 2*p.W ∧
      ∀ {ρ : Type} [Fintype ρ] {H Z : ℝ} (C : Comp d H Z ρ),
        (C.Fixed → 3/2 - (p.a:ℝ)/2 ≤ H+Z) ∧
        ∀ t : ℕ, 1-3*(H-1)-2*Z-H*((t:ℝ)+1)/(count p) ≤ C.D t := by
  obtain ⟨d,hd⟩ := data p
  have hm : 2 ≤ p.M := by
    rw [q.grid]
    have hs : 2 ≤ s := (by decide : 2 ≤ 256).trans q.big
    have hl := Nat.mul_le_mul_right (s^4) (show 1 ≤ q.L from q.positive)
    rw [one_mul] at hl
    exact (by decide : 2 ≤ 2^4).trans ((Nat.pow_le_pow_left hs _).trans hl)
  exact ⟨d,hd,d.lane q,d.queues,d.normalized,d.optimal,d.groups,d.upper hm,
    fun C => ⟨C.fixed_lower,C.drift⟩⟩

end
end DSA.Batch.Change.Fronts
