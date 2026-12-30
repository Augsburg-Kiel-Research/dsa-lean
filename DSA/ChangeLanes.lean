/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFronts

@[expose] public section

/-!
# The optimal unit-height packing and its two groups
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Data
variable (d : Data p m n c)

def fixed (i : Job m n) : ℝ := i.1.val*(d.h:ℝ) +
  match i.2.2 with
  | none => 0
  | some k => k.val*((d.h:ℝ)/n)

theorem local_bounds (i : Job m n) : i.1.val*(d.h:ℝ) ≤ d.fixed i ∧
    d.fixed i + d.instanceOf.height i ≤ (i.1.val+1:ℝ)*d.h := by
  rcases i with ⟨i,a,_|k⟩
  · simp [fixed,instanceOf]; linarith
  have hn := d.np
  have hp := d.hp
  have hk : (k.val:ℝ)+1 ≤ n := by exact_mod_cast k.isLt
  have h := mul_le_mul_of_nonneg_right hk (div_pos hp (Nat.cast_pos.mpr hn)).le
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h
  simp [fixed,instanceOf]
  constructor
  · positivity
  · linarith

theorem ordered (i j : Job m n) (hl : i.1 < j.1) :
    d.fixed i + d.instanceOf.height i ≤ d.fixed j := by
  apply (d.local_bounds i).2.trans
  apply le_trans _ (d.local_bounds j).1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.1.val+1 ≤ j.1.val from hl)) d.hp.le

theorem mono (i j : Job m n) (hl : d.fixed i < d.fixed j) : i.1 ≤ j.1 := by
  by_contra! h
  linarith [d.ordered j i h,d.instanceOf.height_pos j]

theorem same_lane (i : Fin m) (a b : Bool) (k l : Option (Fin n))
    (hm : d.instanceOf.Meet (i,a,k) (i,b,l)) : a = b ∧ k.isSome = l.isSome := by
  have hh : (i.val:ℚ) < m := by exact_mod_cast i.isLt
  cases a <;> cases b <;> cases k <;> cases l <;>
    simp [Instance.Meet,instanceOf] at hm ⊢ <;> linarith [Nat.cast_nonneg (α := ℚ) i.val]

theorem copy_order (i : Fin m) (a : Bool) {k l : Fin n} (hl : k < l) :
    d.fixed (i,a,some k) + d.instanceOf.height (i,a,some k) ≤ d.fixed (i,a,some l) := by
  have hp := d.hp
  have hn := d.np
  have hk : (k.val:ℝ)+1 ≤ l.val := by exact_mod_cast (show k.val+1 ≤ l.val from hl)
  have := mul_le_mul_of_nonneg_right hk (div_pos hp (Nat.cast_pos.mpr hn)).le
  simp [fixed,instanceOf]
  linarith

theorem fit : d.instanceOf.Fits d.fixed 1 := by
  have hp := d.hp
  refine ⟨zero_le_one,fun i => (le_trans (by positivity) (d.local_bounds i).1),?_,?_⟩
  · intro i
    exact (d.local_bounds i).2.trans ((mul_le_mul_of_nonneg_right
      (show (i.1.val:ℝ)+1 ≤ m by exact_mod_cast i.1.isLt) hp.le).trans_eq d.full)
  · rintro ⟨i,a,k⟩ ⟨j,b,l⟩ hn hm
    rcases lt_trichotomy i j with hl|hl|hl
    · exact Or.inl (d.ordered _ _ hl)
    · subst j
      obtain ⟨rfl,he⟩ := d.same_lane i a b k l hm
      cases k <;> cases l <;> simp at hn he
      rename_i k l
      exact (lt_or_gt_of_ne hn).imp (d.copy_order i _ ) (d.copy_order i _)
    · exact Or.inr (d.ordered _ _ hl)

def rank (t : ℚ) (i : Job m n) : ℝ :=
  if i.2.2.isSome then (if t < m+1 then 0 else 1)
  else if t < m+1 then 1 else 0

theorem groups : Single d.instanceOf d.fixed univ (small p d.instanceOf) 1 := by
  intro t
  refine Potential.budget ⟨rank t,?_,?_⟩
  · intro i _
    unfold rank
    split <;> split <;> norm_num
  rintro ⟨i,a,k⟩ hi ⟨j,b,l⟩ hj ha
  have hh := d.mono _ _ ha.2
  have hv : (i.val:ℚ) ≤ j.val := by exact_mod_cast (show i ≤ j from hh)
  have ht := (mem_filter.mp hi).2
  have hu := (mem_filter.mp hj).2
  have hi' : (i.val:ℚ)+1 ≤ m := by exact_mod_cast i.isLt
  have hj' : (j.val:ℚ)+1 ≤ m := by exact_mod_cast j.isLt
  have hp := Nat.cast_nonneg (α := ℚ) i.val
  have hq := Nat.cast_nonneg (α := ℚ) j.val
  rw [change,d.class_eq,d.class_eq]
  cases k <;> cases l <;> simp [rank]
  all_goals
    cases a <;> cases b <;> simp [Instance.Active,instanceOf] at ht hu <;>
      split <;> norm_num <;> linarith

theorem cap {y : Job m n → ℝ} {H : ℝ} (hy : d.instanceOf.Fits y H) (t : ℚ) :
    (d.instanceOf.load t:ℝ) ≤ H := by
  rw [Family.load_total]
  simpa only [zero_add] using Contact.between hy (d.instanceOf.live t) (t := t)
    (fun _ hi => (mem_filter.mp hi).2) hy.nonneg (fun i _ => ⟨hy.bottom i,hy.top i⟩)

theorem load_zero : 1 ≤ (d.instanceOf.load 0:ℝ) := by
  let f := fun i : Fin m => (i,true,(none : Option (Fin n)))
  have hh : univ.image f ⊆ d.instanceOf.live 0 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    simp [f,Instance.Active,instanceOf]
    positivity
  rw [Family.load_total]
  apply le_trans _ (total_subset hh)
  rw [total,sum_image (show Set.InjOn f _ from fun _ _ _ _ he => congrArg Prod.fst he)]
  simp [f,instanceOf,d.full]

theorem normalized : d.instanceOf.peak = 1 := by
  apply le_antisymm (d.instanceOf.peak_le (fun t => by exact_mod_cast d.cap d.fit t))
  apply le_trans _ (d.instanceOf.load_le_peak 0)
  exact_mod_cast d.load_zero

theorem optimal : d.instanceOf.Optimal d.fixed 1 := by
  refine ⟨d.fit,?_⟩
  rintro T ⟨y,hy⟩
  exact d.load_zero.trans (d.cap hy 0)

end Data
end
end DSA.Batch.Change.Fronts
