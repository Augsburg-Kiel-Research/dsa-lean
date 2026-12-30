/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTestPartition

/-!
# Width of exceptional atoms between test representatives

Enlarge the interval of two unmarked slots by one period in either
direction. At each level take all fine cells changing their occupancy
on this enlarged interval, and then enlarge their address neighborhoods.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time Reserve.Variation

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) {d : ℕ} {V : Node ι}
    (hv : V ∈ T.copies d) (hn : V.times.Nonempty) (k l : ℕ)

noncomputable def betweenChanges (i : Fin D) :=
  let P := T.testPartition y hv hn
  let b := ((4*(base D)^8 : ℕ) : ℤ)
  (T.occupiedCopy y hv hn).moving (fineLevel i) P.coord (P.coord k - b) (P.coord l + b)

theorem between_whole (i : Fin D) :
    ∀ x ∈ T.betweenChanges y hv hn k l i, ∀ w,
      (T.mesh y).index (i.val+2) x = (T.mesh y).index (i.val+2) w →
      w ∈ T.betweenChanges y hv hn k l i := by
  intro x hx w he
  apply (T.occupiedCopy y hv hn).moving_whole (fineLevel i) _ _ _ hx
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [occupiedCopy_iff,occupiedCopy_iff]
  exact ⟨(T.region y d {Node.time hn j}).occupied_whole he.symm,
    (T.region y d {Node.time hn j}).occupied_whole he⟩

theorem between_width (i : Fin D) :
    Demand.width (T.mesh y).mass (T.betweenChanges y hv hn k l i) ≤
      (T.testPartition y hv hn).enlarged k l (4*(base D)^8) := by
  let P := T.testPartition y hv hn
  let b := ((4*(base D)^8 : ℕ) : ℤ)
  apply ((T.occupiedCopy y hv hn).weight_moving (fineLevel i) P.coord
    (P.coord k - b) (P.coord l + b) (fun x => ((T.mesh y).mass_pos x).le)).trans
  apply sum_le_sum
  intro j _
  change (if P.coord k - b ≤ P.coord j ∧ P.coord (j+1) ≤ P.coord l + b then P.v j else 0) ≤
    if P.coord j ∈ Icc (P.coord k - b) (P.coord l + b) then P.v j else 0
  split
  · rename_i h
    rw [ite_eq_left (mem_Icc.mpr ⟨h.1,(P.monotone (Nat.le_succ j)).trans h.2⟩)]
  · split <;> first | exact P.nonneg _ | exact le_rfl

noncomputable def testExceptions :=
  univ.biUnion fun i => (T.mesh y).grow i (T.betweenChanges y hv hn k l i)

theorem testExceptions_arithmetic {S : ℚ} (hs : 99 ≤ S) (hd : (D : ℚ) ≤ S) :
    (D : ℚ) * ((1+32*S^56) * (3*(1/S^120))) ≤ 1/S^30 := by
  have hp : (1 : ℚ) ≤ S := by linarith
  have hw : 1 + 32*S^56 ≤ 33*S^56 := by linarith [one_le_pow₀ hp (n := 56)]
  have he : 99 ≤ S^33 := hs.trans (le_self_pow₀ hp (by decide))
  apply (mul_le_mul hd (mul_le_mul_of_nonneg_right hw (by positivity))
    (by positivity) (by positivity)).trans
  field_simp
  norm_num; exact he

theorem testExceptions_width (hk : k ≤ l) (hl : l ≤ V.last)
    (he : (T.testPartition y hv hn).code k = (T.testPartition y hv hn).code l)
    (hu : (T.testPartition y hv hn).coord k ∉ (T.testPartition y hv hn).marked) :
    Demand.width (T.mesh y).mass (T.testExceptions y hv hn k l) ≤ 1/(base D:ℚ)^30 := by
  have hb : 4*(base D)^8 ≤ (T.testPartition y hv hn).radius :=
    Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)
  have hand := (T.testPartition y hv hn).enlargement hk hl hb he hu
  apply (Demand.width_union (fun x => ((T.mesh y).mass_pos x).le) _ _).trans
  apply (sum_le_sum (s := univ) (fun i _ =>
    ((T.mesh y).grow_width i _ (T.between_whole y hv hn k l i)).trans
      (mul_le_mul_of_nonneg_left ((T.between_width y hv hn k l i).trans hand)
        (by positivity)))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hd := T.large
  have hs := base_large T.large
  exact testExceptions_arithmetic (by exact_mod_cast (show 99 ≤ base D by omega))
    (by exact_mod_cast (show D ≤ base D by omega))

end DSA.Parameters.Trial
