/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeLanes
public import DSA.ChangeArea

@[expose] public section

/-!
# Common-slot accounting for the two small families
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

def family (m n : ℕ) (u : Bool) : Finset (Job m n) :=
  univ.image fun ik : Fin m × Fin n => (ik.1,u,some ik.2)

theorem mem_family {u : Bool} {i : Job m n} :
    i ∈ family m n u ↔ ∃ j k, i = (j,u,some k) := by
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,_,he⟩ := mem_image.mp h
    exact ⟨j,k,he.symm⟩
  · rintro ⟨j,k,rfl⟩
    exact mem_image.mpr ⟨(j,k),mem_univ _,rfl⟩

def slot (m : ℕ) (u : Bool) : ℚ := if u then m else 2*m

namespace Data
variable (d : Data p m n c)

theorem copy_small (i : Fin m) (u : Bool) (k : Fin n) :
    (i,u,some k) ∈ small p d.instanceOf := (d.is_small _).mpr rfl

theorem front_big (i : Fin m) (u : Bool) :
    (i,u,none) ∉ small p d.instanceOf := by simp [d.is_small]

theorem family_active (u : Bool) : family m n u ⊆
    active d.instanceOf (small p d.instanceOf) (slot m u) := by
  intro i hi
  obtain ⟨j,k,rfl⟩ := mem_family.mp hi
  apply mem_filter.mpr
  refine ⟨d.copy_small j u k,?_⟩
  have hh : (j.val:ℚ)+1 ≤ m := by exact_mod_cast j.isLt
  have hp := Nat.cast_nonneg (α := ℚ) j.val
  cases u <;> dsimp [slot,Instance.Active,instanceOf] <;> constructor <;> linarith

theorem mass (u : Bool) : total d.instanceOf (family m n u) = 1 := by
  have hinj : Function.Injective (fun ik : Fin m × Fin n => (ik.1,u,some ik.2)) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ he
    simpa using he
  rw [total,family,sum_image hinj.injOn]
  simp [instanceOf]
  have := d.np
  field_simp
  exact d.full

end Data

abbrev Comp (d : Data p m n c) (H Z : ℝ) (ρ : Type) [Fintype ρ] :=
  Comparison d.instanceOf (small p d.instanceOf) p.W H Z ρ

namespace Comp
variable {d : Data p m n c} {H Z : ℝ} {ρ : Type} [Fintype ρ] (C : Comp d H Z ρ)

def amount (u : Bool) (r : Option ρ) := ∑ i ∈ family m n u, C.share i r

theorem nonneg (u : Bool) (r : Option ρ) : 0 ≤ C.amount u r :=
  sum_nonneg fun _ hi => C.portions.nonneg _ (mem_filter.mp (d.family_active _ hi)).1 _

theorem amount_le (u : Bool) (r : Option ρ) :
    C.amount u r ≤ atTime d.instanceOf (small p d.instanceOf) C.share r (slot m u) :=
  sum_le_sum_of_subset_of_nonneg (d.family_active _)
    (fun _ hi _ => C.portions.nonneg _ (mem_filter.mp hi).1 _)

theorem room (u : Bool) (r : ρ) : C.amount u (some r) ≤ C.width r :=
  (C.amount_le _ _).trans (C.rooms _ _)

theorem assigned (u : Bool) : 1-Z ≤ ∑ r : ρ, C.amount u (some r) := by
  have he : ∑ r : Option ρ, C.amount u r = 1 := by
    unfold amount
    rw [sum_comm]
    apply Eq.trans _ (d.mass u)
    exact sum_congr rfl fun i hi => C.portions.sum _ (mem_filter.mp (d.family_active _ hi)).1
  rw [Fintype.sum_option] at he
  linarith [(C.amount_le u none).trans (C.extra _)]

def serves (u : Bool) (r : ρ) (i : Fin m) := ∃ k, 0 < C.share (i,u,some k) (some r)

theorem positive {u : Bool} {r : ρ} (h : 0 < C.amount u (some r)) : ∃ i, C.serves u r i := by
  by_contra hn
  apply h.not_ge
  apply sum_nonpos
  intro j hj
  obtain ⟨i,k,rfl⟩ := mem_family.mp hj
  exact le_of_not_gt fun h => hn ⟨i,k,h⟩

theorem contains {u : Bool} {r : ρ} {i : Fin m} (h : C.serves u r i) :
    ∃ k, Contains (C.windows r) d.instanceOf (i,u,some k) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,C.portions.allowed _ (d.copy_small _ _ _) _ hk⟩

theorem live {u : Bool} {r : ρ} (h : 0 < C.amount u (some r)) :
    (C.windows r).live (slot m u) := by
  obtain ⟨i,hi⟩ := C.positive h
  obtain ⟨k,hk⟩ := C.contains hi
  exact hk.live (mem_filter.mp (d.family_active _
    (mem_family.mpr ⟨i,k,rfl⟩))).2

theorem width_pos (r : ρ) : 0 < C.width r := (Scale.w_pos p).trans_le (C.wide r)

end Comp
end
end DSA.Batch.Change.Fronts
