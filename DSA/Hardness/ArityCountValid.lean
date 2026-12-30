/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountArea

@[expose] public section

/-!
# Verifying the census on a disjoint family of windows

The global bounds use the vacancies and the size of each row.
In each passing window we use the six snapshot equations for that
iteration. No lower bound is assumed on the local multiplicities.
-/

namespace DSA.Hardness.Arity.Phase
open Finset
open Head.Timed (atTime)

variable {ι : Type} {H r a D Φ : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}
    (P : Phase B r a D blocked source) {lo hi : ℕ → ℕ} {T : Finset ℕ}

theorem controlled_sub : (P.census lo hi T).controlled a ⊆ T :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem passing_sub (i : Stage r) : (P.census lo hi T).passing a i ⊆ T :=
  (filter_subset _ _).trans P.controlled_sub

theorem staged (h : P.Tight lo hi T) {i : Stage r} {x : ℕ}
    (hp : x ∈ (P.census lo hi T).passing a i) (k : Fin 6) :
    loadUnits (P.multiplicity (Ico (lo x) (hi x)))
      (atTime (iters r+1) (5*i.val + k.val)) = 21*r :=
  h.load (P.passing_sub i hp) (by omega) ((mem_filter.mp hp).2 k)

theorem valid (h : P.Tight lo hi T)
    (missed : source.card*a ≤ T.card*a + Φ*a + 6*D) :
    (P.census lo hi T).Valid Φ D a where
  missed := missed
  first_space := (h.charge (P.holes 1) (Subset.refl T)).trans_eq
    (P.holes_card 1 (by unfold span; omega))
  terminal_mass := by
    intro x hx
    obtain ⟨H,W,e⟩ := initial_units (P.multiplicity (Ico (lo x) (hi x)))
    have eq := h.load (t := 0) (x := x) (mem_filter.mp hx).1 (by omega) (mem_filter.mp hx).2
    exact ⟨H,W,e.symm.trans eq⟩
  terminal_count := (h.charge (P.row terminal) (filter_subset _ _)).trans (P.row_card _)
  space := fun i k => (h.charge (P.holes (1+(5*i.val+k.val))) P.controlled_sub).trans_eq
    (P.holes_card _ (by unfold span; omega))
  masses := by
    intro i x hx
    have single := (mem_filter.mp (mem_filter.mp hx).1).2
    exact merge_units (P.multiplicity (Ico (lo x) (hi x))) i single
      (P.staged h hx 0) (P.staged h hx 1)
  head_count := fun i => (h.charge (P.row (current i)) (P.passing_sub i)).trans (P.row_card _)
  merge_count := fun i => (h.charge (P.row (part i .parent)) (P.passing_sub i)).trans (P.row_card _)

end DSA.Hardness.Arity.Phase
