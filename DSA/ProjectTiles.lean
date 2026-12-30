/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectGeometry

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! A tiling is an ordered decomposition witnessed by disjointness
and telescoping. The latter computes all partial widths, avoiding any
dependence on the enumeration of the cuts. -/

structure Tiling (R : Seg) (C : Finset ℚ) (T : Finset Seg) : Prop where
  valid : ∀ I ∈ T, Proper I
  sub : ∀ I ∈ T, Contains R I
  start : ∀ I ∈ T, I.1 = R.1 ∨ I.1 ∈ C
  stop : ∀ I ∈ T, I.2 = R.2 ∨ I.2 ∈ C
  clean : ∀ I ∈ T, ∀ x ∈ C, ¬ inside I x
  dis : ∀ I ∈ T, ∀ J ∈ T, I ≠ J → Apart I J
  telescope : ∀ f : ℚ → ℚ, ∑ I ∈ T, (f I.2 - f I.1) = f R.2 - f R.1

variable {R I J : Seg} {C : Finset ℚ} {T : Finset Seg}

theorem tiles (hr : Proper R) (C : Finset ℚ) : ∃ T, Tiling R C T := by
  induction C using Finset.induction_on generalizing R with
  | empty => exact ⟨{R},by
      constructor <;> simp [hr,Contains.refl]⟩
  | @insert x C hx ih =>
    by_cases h : inside R x
    · obtain ⟨A,ha⟩ := ih (R := (R.1,x)) h.1
      obtain ⟨B,hb⟩ := ih (R := (x,R.2)) h.2
      have sep (I) (hi : I ∈ A) (J) (hj : J ∈ B) : Apart I J :=
        Or.inl ((ha.sub _ hi).2.trans (hb.sub _ hj).1)
      have hd : Disjoint A B := disjoint_left.mpr fun i hi hi' =>
        (sep _ hi _ hi').neq (ha.valid _ hi) rfl
      refine ⟨A ∪ B,?_,?_,?_,?_,?_,?_,?_⟩
      · intro I hi
        exact (mem_union.mp hi).elim (ha.valid _) (hb.valid _)
      · intro I hi
        rcases mem_union.mp hi with hi | hi
        · exact Contains.trans (I := (R.1,x)) ⟨le_rfl,h.2.le⟩ (ha.sub _ hi)
        exact Contains.trans (I := (x,R.2)) ⟨h.1.le,le_rfl⟩ (hb.sub _ hi)
      · intro I hi
        rcases mem_union.mp hi with hi | hi
        · exact (ha.start _ hi).imp_right mem_insert_of_mem
        exact .inr (mem_insert.mpr (hb.start _ hi))
      · intro I hi
        rcases mem_union.mp hi with hi | hi
        · exact .inr (mem_insert.mpr (ha.stop _ hi))
        exact (hb.stop _ hi).imp_right mem_insert_of_mem
      · intro I hi y hy hu
        rcases mem_union.mp hi with hi | hi <;> rcases mem_insert.mp hy with rfl | hy
        · exact hu.2.not_ge (ha.sub _ hi).2
        · exact ha.clean _ hi _ hy hu
        · exact hu.1.not_ge (hb.sub _ hi).1
        exact hb.clean _ hi _ hy hu
      · intro I hi J hj hn
        rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
        · exact ha.dis _ hi _ hj hn
        · exact sep _ hi _ hj
        · exact (sep _ hj _ hi).symm
        exact hb.dis _ hi _ hj hn
      · intro f
        rw [sum_union hd,ha.telescope,hb.telescope]
        dsimp only
        ring
    obtain ⟨A,ha⟩ := ih hr
    refine ⟨A,ha.valid,ha.sub,?_,?_,?_,ha.dis,ha.telescope⟩
    · exact fun _ hi => (ha.start _ hi).imp_right mem_insert_of_mem
    · exact fun _ hi => (ha.stop _ hi).imp_right mem_insert_of_mem
    intro I hi y hy hy'
    rcases mem_insert.mp hy with rfl | hy
    · exact h ⟨(ha.sub _ hi).1.trans_lt hy'.1,hy'.2.trans_le (ha.sub _ hi).2⟩
    exact ha.clean _ hi _ hy hy'

namespace Tiling

theorem widths (h : Tiling R C T) : ∑ I ∈ T, width I = width R := h.telescope id

theorem portions (h : Tiling R C T) (J : Seg) : ∑ I ∈ T, portion J I = portion J R :=
  h.telescope (cumulative J)

theorem left_inj (h : Tiling R C T) : Set.InjOn Prod.fst (T : Set Seg) := by
  intro I hi J hj he
  by_contra hn
  change I.1 = J.1 at he
  exact (h.dis I hi J hj hn).no
    ⟨he.trans_lt (h.valid _ hj),he.symm.trans_lt (h.valid _ hi)⟩

theorem count (h : Tiling R C T) : T.card ≤ C.card + 1 := by
  rw [← card_image_of_injOn h.left_inj]
  have hs : T.image Prod.fst ⊆ insert R.1 C := by
    intro x hx
    obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
    exact mem_insert.mpr (h.start I hi)
  exact (card_le_card hs).trans (card_insert_le ..)

theorem fit (h : Tiling R C T) (hj : J ∈ T) (hi : Contains R I)
    (hc : ∀ x ∈ C, ¬ inside I x) (ht : Overlap I J) : Contains J I := by
  apply ht.symm.contains
  rintro (hl|hr)
  · rcases h.start _ hj with he|he
    · exact hl.1.not_ge (he.symm ▸ hi.1)
    exact hc _ he hl
  rcases h.stop _ hj with he|he
  · exact hr.2.not_ge (he.symm ▸ hi.2)
  exact hc _ he hr

theorem fixed (h : Tiling R C T) (hj : J ∈ T) (ha : I.1 ∈ C) (hb : I.2 ∈ C)
    (ht : Overlap I J) : Contains I J :=
  ht.contains (fun ha' => ha'.elim (h.clean _ hj _ ha) (h.clean _ hj _ hb))

end Tiling

end
end DSA.Project
