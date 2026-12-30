/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveRepresentatives
public import DSA.ReserveScore
public import DSA.BandMove

@[expose] public section

/-!
# Transferring the reserve tests

All slots of one copy enter with the same state. At a representative,
the action may read a different fresh draw. The next threshold ignores
that draw, so only a discrepancy of cutoffs can change the test.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t v : ℚ} {s d : ℕ} {V : Node ι}

noncomputable def maskReps (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (V : Node ι) : Finset ℚ := by
  classical
  exact if hv : V ∈ T.copies d then (T.mask_representatives y hv).choose else ∅

theorem maskReps_spec (y : ι → ℚ) (hv : V ∈ T.copies d) :
    T.maskReps y d V ⊆ V.times ∧ (T.maskReps y d V).card ≤ (base D)^200 := by
  rw [maskReps,dite_eq_left hv]
  exact ⟨(T.mask_representatives y hv).choose_spec.1,(T.mask_representatives y hv).choose_spec.2.1⟩

def sameTests (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (t v : ℚ) : Prop :=
  ∃ bad : Finset (T.Atom y), Demand.width (T.mesh y).mass bad ≤ 1/(base D:ℚ)^30 ∧
    ∀ x ∉ bad, ∀ z : Coins ι D, ∀ j : RequestTest D, ∀ w : Raw D,
      T.reserveTerm y z t d j x w = T.reserveTerm y z v d j x w

theorem sameTests.flip (h : T.sameTests y d t v) : T.sameTests y d v t := by
  obtain ⟨b,hb,he⟩ := h
  exact ⟨b,hb,fun x hx z j w => (he x hx z j w).symm⟩

theorem maskRep (y : ι → ℚ) (hv : V ∈ T.copies (d+1)) (ht : t ∈ V.times) :
    ∃ v ∈ T.maskReps y (d+1) V, T.sameTests y d t v := by
  rw [maskReps,dite_eq_left hv]
  obtain ⟨hsub,_,hall⟩ := (T.mask_representatives y hv).choose_spec
  obtain ⟨v,hv',ha⟩ := hall t ht
  have ht' := hsub hv'
  refine ⟨v,hv',?_⟩
  have hgrid (z : Coins ι D) := copy_grid y z hv ht ht'
  rcases ha with he | ⟨hs,b,hb,he⟩
  · refine ⟨∅,by rw [Demand.width,sum_empty]; positivity,?_⟩
    intro x _ z j w
    have hh := sameUnit_grid y z hv (u := T.position (d+1) t)
      (onUnit_mem.mpr ⟨ht,rfl⟩) (onUnit_mem.mpr ⟨ht',he.symm⟩)
    simp only [reserveTerm,Status.next,← gridState_act]
    simp only [hgrid,hh]
  · refine ⟨b,hb,?_⟩
    intro x hx z j w
    obtain ⟨hs₁,hs₂⟩ := hs ((T.mesh y).rowId x)
    simp only [reserveTerm,hgrid,action,stop_coin z hs₁,stop_coin z hs₂,Status.next,Status.act,
      Status.threshold_renew,he x hx]

theorem reserveScore_eval (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D)
    (t : ℚ) (d s : ℕ) (j : RequestTest D) (c : RowId D → Raw D) :
    (∑ r, T.reserveScore y z t d s j r (c r)) =
      ∑ x, if T.lastDraw y t ((T.mesh y).rowId x) d = s then
        T.reserveTerm y z t d j x (c ((T.mesh y).rowId x)) else 0 := by
  rw [← sum_fiberwise univ (T.mesh y).rowId (fun x =>
    if T.lastDraw y t ((T.mesh y).rowId x) d = s then
      T.reserveTerm y z t d j x (c ((T.mesh y).rowId x)) else 0)]
  apply sum_congr rfl
  intro r _
  unfold reserveScore
  split
  · rename_i he
    exact sum_congr rfl fun _ hx => by rw [(mem_filter.mp hx).2,ite_eq_left he]
  · rename_i he
    exact (sum_eq_zero fun _ hx => by rw [(mem_filter.mp hx).2,ite_eq_right he]).symm

theorem reserve_move (z : Coins ι D) (hv : V ∈ T.copies (d+1)) (ht : t ∈ V.times)
    (ht' : v ∈ V.times) (ha : T.sameTests y d t v) (s : ℕ) (j : RequestTest D)
    (c : RowId D → Raw D) :
    (∑ r, T.reserveScore y z t d s j r (c r)) ≤
      (∑ r, T.reserveScore y z v d s j r (c r)) + 1 / (base D : ℚ)^30 := by
  obtain ⟨b,hb,he⟩ := ha
  have h₀ := earlier_copy hv ht (Nat.le_succ d)
  obtain ⟨hc,hp⟩ := sameUnit_ancestors hv ht ht' (Nat.lt_succ_self d)
  have hl (r : RowId D) : T.lastDraw y t r d = T.lastDraw y v r d :=
    sameUnit_draw y r h₀ (u := T.position d t) (onUnit_mem.mpr ⟨T.in_copy _ _,rfl⟩)
      (onUnit_mem.mpr ⟨hc.symm ▸ T.in_copy _ v,hp.symm⟩) le_rfl
  rw [reserveScore_eval,reserveScore_eval]
  apply le_trans _ (add_le_add (le_refl _) hb)
  have hw : Demand.width (T.mesh y).mass b = ∑ x, if x ∈ b then (T.mesh y).mass x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,Demand.width]
  rw [hw,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [hl]
  by_cases hx : x ∈ b
  · rw [ite_eq_left hx]
    split
    · exact (T.reserveTerm_range y z t d j x _).2.trans
        (le_add_of_nonneg_left (T.reserveTerm_range y z v d j x _).1)
    · simpa using ((T.mesh y).mass_pos x).le
  · rw [ite_eq_right hx,add_zero,he x hx]

end DSA.Parameters.Trial
