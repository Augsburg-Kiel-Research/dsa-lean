/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeTour
public import DSA.Hardness.ArityCountScale

@[expose] public section

/-!
# The grid with a fixed number of long divisions

The width released by a red terminal is 840L. The array, all long
divisions and the matching tests are timed independently of any
solution used to certify a Yes instance.
-/

namespace DSA.Hardness.Arity.Scale
open Finset

variable {m q r t L : ℕ} (s : Scale m r t L) (v W : Fin 3 → Fin m → Fin q)

include s in
theorem unit_pos : 0 < 40*L := by have := s.bits_pos; omega

include s in
theorem unit_ge : 6 ≤ 210*L := by have := s.bits_pos; omega

include s in
theorem array_pos : 0 < 420*L*r^t := by
  have := s.bits_pos
  have := s.pos
  positivity

theorem size_eq (_s : Scale m r t L) : 21*(40*L)*r^t = 2*(420*L*r^t) := by ring

def front := build (Grid.Block r) r s.hr t (40*L) s.unit_pos
def calendar := Tests.compile (Tests.program v W L) q (210*L) s.rows_pos s.unit_ge
def tests := (s.calendar v W).tape
def tree := data s.hr s.unit_pos s.size_eq (s.tests v W)
def output := Grid.tape s.pos s.array_pos (s.tree v W)

abbrev Job := Grid.Job r (s.front.J ⊕ (s.calendar v W).Job)

theorem spec : Spec (Grid.Block r) r t (40*L) s.front :=
  specification _ r s.hr t s.unit_pos

theorem reds : (Grid.reds s.front.P).card = m := (red_count s.hr t s.unit_pos).trans s.rows.symm

theorem terminal_balance :
    m + s.front.P.blues.card = 2*r^2*r^t := by
  have h := Grid.color_total s.front.P
  rw [s.reds,s.spec.terminals,Grid.block_card] at h
  exact h

theorem jobs : Fintype.card (s.Job v W) ≤ (56*L+35)*m := by
  unfold Job
  rw [Grid.job_card s.pos,Fintype.card_sum,calendar,Tests.program_jobs]
  have h := s.spec.jobs
  rw [Grid.block_card] at h
  have red := s.spec.red
  rw [s.reds,Grid.block_card] at red
  have := s.rows_pos
  rw [Nat.add_mul, Nat.add_mul (56*L) 35 m]
  omega

theorem slots : (s.output v W).T + 1 = 56*L*m+(5*r-3)*t+4*r+18 := by
  have time : (s.front.P.splice (s.tests v W)).T = (5*r-3)*t+1+(s.tests v W).T := by
    change s.front.P.T + 1 + _ = _
    rw [s.spec.time]
  have ts : (s.tests v W).T + 1 = 56*L*m+16 :=
    Tests.program_slots v W L _ s.rows_pos s.unit_ge
  rw [output,Grid.slots]
  change (s.front.P.splice (s.tests v W)).T + 1 + _ + _ = _
  rw [time]
  omega

theorem test_heights :
    (s.tests v W).heights ⊆ {210*L-1,210*L,210*L+1} := by
  intro x hx
  obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
  have h : 210*L-1 ≤ (s.tests v W).height i ∧ (s.tests v W).height i ≤ 210*L+1 :=
    Tests.compile_bounds _ _ _ _ _ i
  simp only [mem_insert, mem_singleton]
  omega

theorem distinct : (s.output v W).heights.card ≤ 11*t+6 := by
  have tests : (s.tests v W).heights.card ≤ 3 := by
    refine (card_le_card (s.test_heights v W)).trans ?_
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (by rw [card_singleton])) _)
  have h := Grid.heights_card s.pos s.array_pos (s.tree v W)
  change (s.output v W).heights.card ≤ (s.front.P.splice (s.tests v W)).heights.card + 2 at h
  rw [Prefix.splice_heights] at h
  have uni := card_union_le s.front.P.heights (s.tests v W).heights
  have := s.spec.distinct
  omega

variable {v W}

theorem output_peak (hw : Lists v W) :
    (s.output v W).input.peak = ((4*(2*r^2)*(420*L*r^t) : ℕ) : ℚ) := by
  have h := Tests.program_peak hw L s.rows_pos s.unit_ge
  rw [show 4*(210*L) = 21*(40*L) by omega] at h
  exact peak s.hr s.unit_pos s.array_pos s.size_eq (s.tests v W) s.rows h

theorem yes (p : Plan v W 1) :
    ∃ z, (s.output v W).Packed z (4*(2*r^2)*(420*L*r^t)) := by
  obtain ⟨lay⟩ := Tests.program_layout p L s.rows_pos s.unit_ge
  rw [show 4*(210*L) = 21*(40*L) by omega] at lay
  exact place s.hr s.unit_pos s.array_pos s.size_eq (s.tests v W) s.rows lay

end DSA.Hardness.Arity.Scale
