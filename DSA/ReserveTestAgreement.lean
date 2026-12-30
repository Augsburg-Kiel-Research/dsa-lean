/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTestWidth

/-!
# Threshold agreement on the enlarged time interval

For an atom outside the exceptional set, each occupied fine cell close
enough to affect its mask is constant on both periods. This applies to
the entire period in the atom's own row.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time Reserve.Variation

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) {d : ℕ} {V : Node ι}
    (hv : V ∈ T.copies d) (hn : V.times.Nonempty) {k l : ℕ}

theorem period_in_window {j : ℕ} (hj : k ≤ j) (hl : j ≤ l) {r : RowId D}
    {t : ℚ} (ht : t ∈ T.period d (Node.time hn j) r) :
    let P := T.testPartition y hv hn
    let b := ((4*(base D)^8 : ℕ) : ℤ)
    ∃ a ≤ V.last, Node.time hn a = t ∧ P.coord a ∈ Icc (P.coord k - b) (P.coord l + b) := by
  let P := T.testPartition y hv hn
  obtain ⟨hm,hp⟩ := mem_period.mp ht
  rw [copyAt_eq hv (Node.time_mem hn j)] at hm
  obtain ⟨a,ha,rfl⟩ := Node.time_surj hn hm
  have hw := samePeriod_dist T.large hp
  rw [← T.testPartition_coord y hv hn a,← T.testPartition_coord y hv hn j] at hw
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hw
  refine ⟨a,ha,rfl,mem_Icc.mpr ⟨?_,?_⟩⟩
  · exact (sub_le_sub (P.monotone hj) le_rfl).trans h₁
  · exact h₂.trans (add_le_add_left (P.monotone hl) _)

theorem test_agreement (hk : k ≤ l) (r : RowId D) {x : T.Atom y}
    (hx : x ∉ T.testExceptions y hv hn k l) (i : Fin D) :
    T.MaskAgreement y d (T.period d (Node.time hn l) r) (T.period d (Node.time hn k) r) i x := by
  let P := T.testPartition y hv hn
  let b := ((4*(base D)^8 : ℕ) : ℤ)
  intro w hw s hs t ht
  have ho : w ∉ T.betweenChanges y hv hn k l i :=
    fun h => hx (mem_biUnion.mpr ⟨i,mem_univ _,(T.mesh y).grow_mem h hw⟩)
  obtain ⟨a,ha,rfl,hu⟩ := T.period_in_window y hv hn hk le_rfl hs
  obtain ⟨c,hc,rfl,hv'⟩ := T.period_in_window y hv hn le_rfl hk ht
  have he := Bool.eq_iff_iff.mp ((T.occupiedCopy y hv hn).stationary (fineLevel i) P.coord
    (P.coord k - b) (P.coord l + b) P.monotone ho ha hc hu hv')
  rw [occupiedCopy_iff,occupiedCopy_iff] at he
  exact he

theorem test_cutoff (hk : k ≤ l) {x : T.Atom y} (hx : x ∉ T.testExceptions y hv hn k l) :
    (T.selection y d (T.period d (Node.time hn l) ((T.mesh y).rowId x))).mask.cutoff x =
      (T.selection y d (T.period d (Node.time hn k) ((T.mesh y).rowId x))).mask.cutoff x :=
  cutoff_eq ⟨_,mem_period.mpr ⟨T.in_copy _ _,fun _ => Iff.rfl⟩⟩
    ⟨_,mem_period.mpr ⟨T.in_copy _ _,fun _ => Iff.rfl⟩⟩
    (T.test_agreement y hv hn hk _ hx)

end DSA.Parameters.Trial
