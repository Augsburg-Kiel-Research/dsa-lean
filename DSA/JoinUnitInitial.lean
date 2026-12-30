/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUnitLink
public import DSA.JoinUnitTotal

@[expose] public section

/-!
# The all-unit refinement of the marked queues

A marked queue's integer height is at most 2T/z. The bound
depends on Q and the inverse accuracy but is independent of M.
-/
namespace DSA.Join.BatchPair
open Batch Finset Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} {A : ℕ} (R : Queues X p κ)

def maxUnits (Q A : ℕ) := 2*maxRatio Q A*A*maxPieces Q A

theorem max_units (hA : 1/p.a ≤ (A:ℚ)) : 2*cutoff p/z p ≤ maxUnits p.Q A := by
  have he : 2*cutoff p/z p = 2*(cutoff p/p.u)*(1/p.a)*2^depth p := by
    have := p.up
    have := p.pos
    unfold z Params.g
    field_simp
  have ht := div_pos (cut_pos p) p.up
  have ha := p.pos
  rw [he,maxUnits]
  push_cast
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (ratio_le hA) (by norm_num)) hA
    (by positivity) (by positivity)) (by exact_mod_cast copies_le hA) (by positivity) (by positivity)

theorem max_units_pos (hA : 1/p.a ≤ (A:ℚ)) : 0 < maxUnits p.Q A :=
  Nat.cast_pos.mp ((div_pos (mul_pos (by decide) (cut_pos p)) (z_pos p)).trans_le (max_units hA))

def whole := (upper R).scale (z p)⁻¹ (inv_pos.mpr (z_pos p))

def blocks (i : R.family.Object) := units R.family.objects p.g i * 2^depth p

theorem integral_whole : (whole R).Integral (blocks R) := by
  intro i
  have hu := (integral_state R (e := 0) (fun _ => Nat.zero_le _))
    (⟨i,⟨0,by simp⟩⟩ : Copy (tag R) 0)
  simpa [integer,state,refineBy,each,ticks,whole,blocks,Instance.scale,Instance.resize] using hu

theorem compatible_whole (hc : Queue.Compatible X R.tag) :
    Queue.Compatible (whole R) (tag R) := by
  intro i j hh
  obtain ⟨hw,hf⟩ := upper_compatible R hc i j hh
  exact ⟨congrArg ((z p)⁻¹ * ·) hw,hf⟩

noncomputable def initialUnits (q : κ) :=
  univ.sup (fun i : R.family.Object =>
    if tag R i = q ∧ 0 < initial R q then blocks R i - 1 else 0)

theorem blocks_pos (i) : 0 < blocks R i := by
  have hu := (whole R).pos i
  rw [integral_whole] at hu
  exact_mod_cast hu

theorem blocks_eq (hc : Queue.Compatible X R.tag) {i j} (hh : tag R i = tag R j) :
    blocks R i = blocks R j := by
  have hu := (compatible_whole R hc i j hh).1
  rw [integral_whole,integral_whole] at hu
  exact_mod_cast hu

theorem initial_units_eq (hc : Queue.Compatible X R.tag) (i) :
    initialUnits R (tag R i) =
      if 0 < initial R (tag R i) then blocks R i - 1 else 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : tag R j = tag R i
    · simp [hj,blocks_eq R hc hj]
    · simp [hj]
  · unfold initialUnits
    apply le_trans _ (le_sup (s := univ) (mem_univ i))
    simp

theorem unit_plan (hA : 1/p.a ≤ (A:ℚ)) (hc : Queue.Compatible X R.tag)
    (hx : X.peak = 1) :
    Units.Plan (whole R) (blocks R) (tag R) (initialUnits R) (maxUnits p.Q A) where
  integral := integral_whole R
  compatible := compatible_whole R hc
  start i hi := by
    rw [initial_units_eq R hc] at hi ⊢
    split
    · exact (Nat.sub_add_cancel (blocks_pos R i)).symm
    · split at hi <;> simp_all
  bound q := by
    refine lt_of_le_of_lt (b := maxUnits p.Q A - 1) ?_ (Nat.sub_lt (max_units_pos hA) (by decide))
    apply Finset.sup_le
    intro j _
    split
    · rename_i h
      have hh := (plan R hc hx).marked j (by rw [h.1]; exact h.2)
      have hu := (div_le_div_of_nonneg_right hh (z_pos p).le).trans (max_units hA)
      rw [div_eq_inv_mul] at hu
      change (whole R).height j ≤ _ at hu
      rw [integral_whole] at hu
      exact Nat.sub_le_sub_right (Nat.cast_le.mp hu) _
    · exact Nat.zero_le _
  used q hq := by
    by_contra! h
    exact hq.not_ge (Finset.sup_le fun i _ => by simp [h i])

end DSA.Join.BatchPair
