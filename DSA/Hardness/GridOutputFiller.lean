/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridOutputSize
public import DSA.Hardness.FillerPlace

@[expose] public section

/-!
# Optional constant-load versions of the two grids

The rows, ordinary divisions, and columns have full load throughout.
Only the suffix needs unit requests, at most six per row and slot for
the smaller scale and one per row and slot for the larger scale.
-/

namespace DSA.Hardness.Grid
open Finset

variable {m q d L a b c : ℕ} {I : Type} [Fintype I]

private theorem extra_on_window (P : Prefix I) (K h n : ℕ)
    (floor : ∀ t : ℕ, t ≤ P.T →
      (K : ℚ) ≤ P.input.load t + ((if h ≤ t ∧ t < h+n then c else 0 : ℕ) : ℚ)) :
    Fintype.card (P.Extra K) ≤ n*c := by
  have bound (t : ℕ) (ht : t ∈ range (P.T+1)) :
      P.extraCount K t ≤ if t ∈ Ico h (h+n) then c else 0 := by
    have le := floor t (Nat.le_of_lt_succ (mem_range.mp ht))
    rw [P.load_nat, ← Nat.cast_add, Nat.cast_le] at le
    simp only [mem_Ico, Prefix.extraCount]
    omega
  rw [P.extra_card]
  refine (sum_le_sum bound).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have sub : (range (P.T+1)).filter (· ∈ Ico h (h+n)) ⊆ Ico h (h+n) :=
    fun _ e => (mem_filter.mp e).2
  exact Nat.mul_le_mul_right _ ((card_le_card sub).trans (by rw [Nat.card_Ico]; omega))

namespace Scale
variable (s : Scale m d L)

theorem output_extra (hb : 0 < b) (ha : 0 < a) (he : 7*b*3^d = 2*a) (S : Prefix I)
    (floor : ∀ t : ℕ, t ≤ S.T → ((m*(7*b) : ℕ) : ℚ) ≤ S.input.load t + (c : ℚ)) :
    Fintype.card ((tape s.pos ha (data hb he S)).Extra (4*(2*d^2)*a)) ≤ (S.T+1)*c := by
  let R := Block d
  let T := middle R d b hb S
  let P := data hb he S
  have size : Fintype.card R = 2*d^2 := block_card d
  have ht : T.T = 8*d+1+S.T := middle_time R d hb S
  have endT : afterTests d T = 10*d+1+(S.T+1) := by
    rw [afterTests, ht]
    omega
  have e : Fintype.card R*(7*b*3^d) = 2*(2*d^2)*a := by rw [he,size]; ring
  refine extra_on_window _ _ (10*d+1) _ ?_
  intro t top
  change t ≤ afterTests d T+2*d at top
  by_cases r : t ≤ 2*d
  · rw [rows_full s.pos ha P t r]
    exact le_add_of_nonneg_right (by positivity)
  by_cases l : afterTests d T ≤ t
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [columns_full s.pos ha P i (by omega)]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*d ≤ t from by omega)
  change _ ≤ (tape s.pos ha P).input.load _ + _
  rw [test_load s.pos ha P i (by change i ≤ T.T; omega)]
  by_cases early : i ≤ 8*d
  · rw [middle_left _ _ hb S early,e,← Nat.cast_add,
      show 2*(2*d^2)*a+2*(2*d^2)*a = 4*(2*d^2)*a by ring]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 8*d+1 ≤ i from by omega)
  have last : j ≤ S.T := by omega
  have win : 10*d+1 ≤ 2*d+(8*d+1+j) ∧ 2*d+(8*d+1+j) < 10*d+1+(S.T+1) := by omega
  rw [middle_right _ _ hb S last,ite_eq_left win]
  have add : 2*(2*d^2)*a + (Fintype.card R*3^d - rooms R d)*(7*b) + m*(7*b) =
      4*(2*d^2)*a := by
    have red : rooms R d = m := s.rooms_eq.symm
    have le : rooms R d ≤ Fintype.card R*3^d := by
      have := blue_count R d hb
      omega
    rw [add_assoc, ← red, ← Nat.add_mul, Nat.sub_add_cancel le,
      show Fintype.card R*3^d*(7*b) = 2*(2*d^2)*a from (by rw [← e]; ring)]
    ring
  rw [← add, Nat.cast_add, Nat.cast_add, add_assoc, add_assoc, add_assoc]
  exact add_le_add_right (add_le_add_right (floor j last) _) _

variable {v W : Fin 3 → Fin m → Fin q}

theorem small_extra (hw : Lists v W) :
    Fintype.card ((s.small v W).Extra (4*(2*d^2)*(42*3^d))) ≤ (84*L*m+25)*(6*m) := by
  have h := s.output_extra (by decide : 0 < 12) s.small_pos s.small_width (s.smallTests v W)
    (c := 6*m) (GridFour.floor hw L s.rows_pos)
  rw [smallTests,GridFour.slots] at h
  exact h

theorem large_extra (hw : Lists v W) :
    Fintype.card ((s.large v W).Extra (4*(2*d^2)*(420*L*3^d))) ≤ (56*L*m+16)*m := by
  have floor := Tests.program_floor hw L s.rows_pos s.unit_ge
  rw [show 4*(210*L) = 7*(120*L) by omega] at floor
  have h := s.output_extra s.unit_pos s.large_pos s.large_width (s.largeTests v W) floor
  rw [largeTests,largeCalendar,Tests.program_slots] at h
  exact h

theorem small_filled_jobs (hw : Lists v W) :
    Fintype.card (s.SmallJob v W ⊕ (s.small v W).Extra (4*(2*d^2)*(42*3^d))) ≤
      (84*L+31)*m+1 + (84*L*m+25)*(6*m) := by
  rw [Fintype.card_sum, s.small_jobs]
  exact Nat.add_le_add_left (s.small_extra hw) _

theorem large_filled_jobs (hw : Lists v W) :
    Fintype.card (s.LargeJob v W ⊕ (s.large v W).Extra (4*(2*d^2)*(420*L*3^d))) ≤
      (56*L+25)*m+1 + (56*L*m+16)*m := by
  rw [Fintype.card_sum, s.large_jobs]
  exact Nat.add_le_add_left (s.large_extra hw) _

end Scale
end DSA.Hardness.Grid
