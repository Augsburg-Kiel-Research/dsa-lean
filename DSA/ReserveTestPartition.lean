/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveMaskLocal
public import DSA.DrawSource

/-!
# Partition of a copy for the reserve tests

Use twice the radius of a stopping window. A busy period at any row of a
slot contributes all of its variation to the enlarged window of the slot.
Consequently every row stops at each unmarked slot.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time Reserve.Variation

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) {d : ℕ} {V : Node ι}
    (hv : V ∈ T.copies d) (hn : V.times.Nonempty)

noncomputable def testPartition : Partition :=
  (T.occupiedCopy y hv hn).partition (T.mesh y).mass
    (fun x => ((T.mesh y).mass_pos x).le)
    (coord (marks T.envelopes (markSize D) V) ∘ Node.time hn)
    ((coord_mono _).comp (Node.time_mono hn))
    (by have := T.large; have := base_large T.large; omega : 8 ≤ base D)

theorem testPartition_count :
    ((range (V.last+1)).image (T.testPartition y hv hn).code).card ≤ (base D)^200 :=
  (T.occupiedCopy y hv hn).representatives
    (fun x => ((T.mesh y).mass_pos x).le) (T.mesh y).total.le _
    ((coord_mono _).comp (Node.time_mono hn))
    (by have := T.large; have := base_large T.large; omega) (by have := base_large T.large; omega)

theorem testPartition_coord (k : ℕ) :
    (T.testPartition y hv hn).coord k = T.position d (Node.time hn k) :=
  (axis_eq hv (Node.time_mem hn k)).symm

theorem nearChange_window (k : ℕ) (u : ℤ)
    (hu : u ∈ Icc ((T.testPartition y hv hn).coord k - ((4*(base D)^8 : ℕ) : ℤ))
      ((T.testPartition y hv hn).coord k + ((4*(base D)^8 : ℕ) : ℤ))) :
    T.nearChange y hv hn u ≤
      let P := T.testPartition y hv hn
      window P.v P.coord P.n P.radius (P.coord k) := by
  let P := T.testPartition y hv hn
  change (∑ j ∈ range P.n, if u - ((4*(base D)^8 : ℕ) : ℤ) ≤ P.coord j ∧
        P.coord (j+1) ≤ u + ((4*(base D)^8 : ℕ) : ℤ) then P.v j else 0) ≤
    window P.v P.coord P.n P.radius (P.coord k)
  apply sum_le_sum
  intro j _
  split
  · rename_i h
    have hm : P.coord j ≤ P.coord (j+1) := P.monotone (Nat.le_succ j)
    have h₁ : P.coord k - ((4*(base D)^8 : ℕ) : ℤ) ≤ u := (mem_Icc.mp hu).1
    have h₂ : u ≤ P.coord k + ((4*(base D)^8 : ℕ) : ℤ) := (mem_Icc.mp hu).2
    have he : P.radius = 8*(base D)^8 := rfl
    have hw : P.coord k ∈ Icc (P.coord j - P.radius) (P.coord j + P.radius) := by
      rw [mem_Icc,he]
      omega
    rw [ite_eq_left hw]
  · split <;> first | exact P.nonneg _ | exact le_rfl

theorem testPartition_stop {k : ℕ} (hk : k ≤ V.last)
    (hu : (T.testPartition y hv hn).coord k ∉ (T.testPartition y hv hn).marked) (r : RowId D) :
    T.stopsHere y (Node.time hn k) r d := by
  have ht := Node.time_mem hn k
  refine ⟨⟨V,hv,ht⟩,Or.inr ?_⟩
  rw [copyAt_eq hv ht]
  rintro ⟨_,_,x,hx,hb⟩
  have hu' := samePeriod_dist T.large (mem_period.mp hx).2
  rw [← T.testPartition_coord y hv hn k] at hu'
  exact hb.not_ge ((T.nearChange_window y hv hn k _ hu').trans
    ((T.testPartition y hv hn).unmarked hk hu))

end DSA.Parameters.Trial
