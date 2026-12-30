/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridTimeLoad
public import DSA.Hardness.Heights

@[expose] public section

/-!
## Peak and heights of the timed square array

The walls use one half of the peak throughout the middle. They are
the only additional active requests there. The array introduces at
most two distinct new heights, since its short final blocks have
the same height as the initial parents in the middle.
-/

namespace DSA.Hardness.Grid
open Finset Spacing

variable {u a H : ℕ} {I : Type} {S : Prefix I}
  (hu : 0 < u) (ha : 0 < a) (P : Middle u a S)

theorem height_le (hs : ∀ i, S.height i ≤ 4*a) (j : Job u I) :
    (tape hu ha P).height j ≤ 4*a := by
  rcases j with b | c | i | c | f | k
  · exact le_rfl
  · exact show a ≤ 4*a by omega
  · exact hs i
  · exact show a ≤ 4*a by omega
  · exact le_rfl
  · exact show 2*a ≤ 4*a by omega

section Counts
variable [Fintype I]

theorem test_load (t : ℕ) (ht : t ≤ S.T) :
    (tape hu ha P).input.load (2*u+t : ℕ) =
      ((2*(2*u^2)*a : ℕ) : ℚ) + S.input.load t := by
  rw [Prefix.load_nat, Prefix.load_nat, ← Nat.cast_add, Nat.cast_inj]
  simp only [Instance.live, sum_filter, Prefix.active_iff, Fintype.sum_sum_type,
    active_test_slot hu ha P t ht, wall, test, Sum.inr.injEq, Sum.inl.injEq,
    reduceCtorEq, exists_false, or_false, false_or, false_and, exists_eq',
    ite_false, ite_true, sum_const_zero, add_zero, zero_add]
  change (∑ _ : Cell u, a) + _ = _
  rw [sum_const,card_univ,cell_card,smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  have act : (tape hu ha P).input.Active (test i) (2*u+t : ℕ) ↔ S.Active i t :=
    ((tape hu ha P).active_iff _ _).trans (test_active hu ha P i t)
  by_cases h : S.Active i t
  · rw [ite_eq_left h]
    exact ite_eq_left (act.mpr h)
  · rw [ite_eq_right h]
    exact ite_eq_right (mt act.mp h)

theorem peak (hs : S.input.peak ≤ ((2*(2*u^2)*a : ℕ) : ℚ)) :
    (tape hu ha P).input.peak = ((4*(2*u^2)*a : ℕ) : ℚ) := by
  have bottom := (tape hu ha P).input.load_le_peak ((0 : ℕ) : ℚ)
  rw [rows_full hu ha P 0 (Nat.zero_le _)] at bottom
  refine le_antisymm ?_ bottom
  obtain ⟨t,ht,eq⟩ := (tape hu ha P).peak_at_slot
  change t ≤ afterTests u S+2*u at ht
  rw [eq]
  by_cases r : t ≤ 2*u
  · rw [rows_full hu ha P t r]
  by_cases l : afterTests u S ≤ t
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [columns_full hu ha P i (by omega)]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 2*u ≤ t from by omega)
  rw [test_load hu ha P i (by unfold afterTests at l; omega)]
  exact (add_le_add_right ((S.input.load_le_peak _).trans hs) _).trans_eq
    (by rw [← Nat.cast_add, ← add_mul, ← add_mul])

theorem heights : (tape hu ha P).heights = insert a (insert (4*a) S.heights) := by
  ext n
  simp only [Prefix.mem_heights, mem_insert]
  constructor
  · rintro ⟨(b | c | i | c | f | k),rfl⟩
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr ⟨i,rfl⟩)
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨_,P.size (corner hu)⟩)
  · rintro (rfl | rfl | ⟨i,rfl⟩)
    · exact ⟨wall ((corner hu).1,(corner hu).1),rfl⟩
    · exact ⟨initial (corner hu),rfl⟩
    · exact ⟨test i,rfl⟩

theorem heights_card : (tape hu ha P).heights.card ≤ S.heights.card + 2 := by
  rw [heights]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)

end Counts

variable {hu ha P} {y : Job u I → ℕ}

theorem restrict (hp : (tape hu ha P).Packed y H) : S.Packed (y ∘ test) H := by
  refine ⟨hp.nonneg, fun i => hp.bottom (test i), fun i => hp.top (test i), ?_⟩
  intro i j ne meet
  exact hp.sep (test i) (test j) (by simpa [test] using ne) ((test_meet hu ha P i j).mpr meet)

theorem avoid_wall (hp : (tape hu ha P).Packed y H) (i : I) (c : Cell u) :
    Separate (y (test i)) (S.height i) (y (wall c)) a := by
  have hi := (test_active hu ha P i (S.start i)).mpr ⟨le_rfl,S.valid i⟩
  have hw := wall_test hu ha P c _ (Nat.le_of_lt_succ ((S.valid i).trans_le (S.endBy i)))
  exact hp.apart hi hw (by simp [test,wall])

theorem walls_apart (hp : (tape hu ha P).Packed y H) (c d : Cell u) (ne : c ≠ d) :
    Separate (y (wall c)) a (y (wall d)) a :=
  hp.apart (wall_test hu ha P c 0 (Nat.zero_le _)) (wall_test hu ha P d 0 (Nat.zero_le _))
    (by simpa [wall] using ne)

end DSA.Hardness.Grid
