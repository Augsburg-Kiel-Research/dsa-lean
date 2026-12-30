/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridOutput
public import DSA.Hardness.GridFourHeights
public import DSA.Hardness.CompileCounts

@[expose] public section

/-!
# Exact dimensions at the two grid scales

For a fixed side, the root terms in the count of requests in the
tree cancel the extra array requests except for one. Thus the array
and tree together cost exactly seven requests per row plus one.
-/

namespace DSA.Hardness.Grid.Scale

variable {m q d L : ℕ} (s : Scale m d L) (v W : Fin 3 → Fin m → Fin q)

abbrev SmallJob := Job d ((build (Block d) d 12 (by decide)).J ⊕
  (GridFour.calendar v W L s.rows_pos).Job)

abbrev LargeJob := Job d ((build (Block d) d (120*L) s.unit_pos).J ⊕
  (s.largeCalendar v W).Job)

theorem small_jobs : Fintype.card (s.SmallJob v W) = (84*L+31)*m+1 := by
  unfold SmallJob
  rw [s.output_jobs, GridFour.jobs]
  ring

theorem large_jobs : Fintype.card (s.LargeJob v W) = (56*L+25)*m+1 := by
  unfold LargeJob
  rw [s.output_jobs, largeCalendar, Tests.program_jobs]
  ring

theorem small_slots : (s.small v W).T+1 = 84*L*m+12*d+27 := by
  rw [small,smallData,s.output_slots,smallTests,GridFour.slots]
  omega

theorem large_slots : (s.large v W).T+1 = 56*L*m+12*d+18 := by
  rw [large,largeData,s.output_slots,largeTests,largeCalendar,Tests.program_slots]
  omega

theorem small_max :
    (s.small v W).heightBound (4*(42*3^d)) ∧ ∃ j, (s.small v W).height j = 4*(42*3^d) :=
  s.output_max (by decide : 0 < 12) s.small_pos s.small_width (s.smallTests v W)
    (fun i => (GridFour.max v W L s.rows_pos i).trans (by decide))

theorem large_tests_max : (s.largeTests v W).heightBound (210*L+1) :=
  fun i => (Tests.compile_bounds _ _ _ _ _ i).2

theorem large_max :
    (s.large v W).heightBound (4*(420*L*3^d)) ∧ ∃ j, (s.large v W).height j = 4*(420*L*3^d) :=
  s.output_max s.unit_pos s.large_pos s.large_width (s.largeTests v W)
    (fun i => (s.large_tests_max v W i).trans (by have := s.bits_pos; omega))

theorem small_distinct : (s.small v W).heights.card = 5*d+5 :=
  distinct_at_scale s.pos s.small_pos rfl (GridFour.heights v W L s.rows_pos) (s.smallData v W)

theorem large_tests_heights :
    (s.largeTests v W).heights = {210*L-1,210*L,210*L+1} := by
  ext x
  simp only [Prefix.mem_heights, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    have h : 210*L-1 ≤ (s.largeTests v W).height i ∧ (s.largeTests v W).height i ≤ 210*L+1 :=
      Tests.compile_bounds _ _ _ _ _ i
    omega
  · let r : Fin m := ⟨0,s.rows_pos⟩
    have h : (s.largeCalendar v W).Prepared (210*L) := Tests.compile_prepared _ _ _ _ _
    have ht := h.initial_height (n := 0) (by decide)
    rintro (rfl | rfl | rfl)
    · exact ⟨_,ht 1 r⟩
    · exact ⟨_,ht 2 r⟩
    · exact ⟨_,ht 0 r⟩

open Finset

private theorem residue (d : ℕ) : 3^d % 2 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ]; omega

theorem large_distinct : (s.large v W).heights.card = 5*d+6 := by
  let U := build (Block d) d (120*L) s.unit_pos
  let a := 420*L*3^d
  let X : Finset ℕ := {210*L-1,210*L,210*L+1}
  have old : U.P.heights.card = 5*d+1 :=
    build_distinct_exact (Block d) (corner s.pos) d s.unit_pos
  have pos := s.bits_pos
  have cX : X.card = 3 := by
    unfold X
    rw [card_insert_of_notMem,card_insert_of_notMem,card_singleton]
    · simp
    · simp only [mem_insert,mem_singleton]; omega
  have big : 420*L ≤ a := Nat.le_mul_of_pos_right _ (by positivity)
  have miss : a ∉ U.P.heights := by
    intro hx
    obtain ⟨i,hi⟩ := Prefix.mem_heights.mp hx
    obtain ⟨k,_,hk⟩ := build_multiple (Block d) d s.unit_pos i
    have h : 420*3^d = k*120 := Nat.eq_of_mul_eq_mul_right pos (by
      calc
        420*3^d*L = a := by unfold a; ring
        _ = k*(120*L) := hi.symm.trans hk
        _ = k*120*L := by ring)
    have := residue d
    omega
  have diss : Disjoint U.P.heights X := by
    apply disjoint_left.mpr
    intro x hx hh
    obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
    have h : 3*(120*L) ≤ U.P.height i := build_min (Block d) d s.unit_pos i
    simp only [X, mem_insert,mem_singleton] at hh
    omega
  have high : 4*a ∉ U.P.heights ∪ X := by
    intro hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨i,hi⟩ := Prefix.mem_heights.mp hx
      have h : U.P.height i ≤ 2*a := (specification (Block d) d s.unit_pos).max i |>.trans_eq
        s.large_width
      omega
    · simp only [X, mem_insert,mem_singleton] at hx
      omega
  have wall : a ∉ insert (4*a) (U.P.heights ∪ X) := by
    simp only [X,mem_insert,mem_union,mem_singleton]
    rintro (eq | hx | eq | eq | eq)
    · omega
    · exact miss hx
    · omega
    · omega
    · omega
  rw [large, Grid.heights, middle, Prefix.splice_heights, s.large_tests_heights]
  change (insert a (insert (4*a) (U.P.heights ∪ X))).card = _
  rw [card_insert_of_notMem wall,card_insert_of_notMem high,card_union_of_disjoint diss,old,cX]

end DSA.Hardness.Grid.Scale
