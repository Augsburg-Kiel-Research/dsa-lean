/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAM
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace DSA.RAM.Peak
open Exact

/-! The maximum prefix sum of the signed events equals the
peak. Departures precede arrivals at equal times. A prefix inside a
tie is dominated by the load at a genuine time slot. -/

open Finset
open Exact.Events

variable {n r : ℕ} (e : Events n) (h : Fin n → ℕ)

def total (r : ℕ) := ∑ i ∈ active e r, h i

def maximum : ℕ → ℕ
  | 0 => 0
  | j+1 => max (maximum j) (total e h (j+1))

def change (r : ℕ) : ℕ × ℕ :=
  if hr : r < 2*n then
    let a := e ⟨r,hr⟩
    if a.2 then (h a.1,0) else (0,h a.1)
  else (0,0)

variable {e h} {X : Instance (Fin n)}

theorem start (e : Events n) (h : Fin n → ℕ) : total e h 0 = 0 := by
  have ha : active e 0 = ∅ := by ext; simp [active,Live]
  simp [total,ha]

theorem next (u : e.Sorted X) (h : Fin n → ℕ) (hr : r < 2*n) :
    total e h r + (change e h r).1 = total e h (r+1) + (change e h r).2 := by
  obtain ⟨i,b,he⟩ : ∃ i b, e ⟨r,hr⟩ = (i,b) := ⟨_,_,rfl⟩
  simp only [total,change,dite_eq_left hr,he]
  cases b
  · obtain ⟨hi,hj⟩ := u.departure he
    have hh : active e (r+1) = (active e r).erase i := by
      ext
      rw [mem_erase,Events.mem,Events.mem,hj]
    simpa [hh] using (sum_erase_add _ h (Events.mem.mpr hi)).symm
  obtain ⟨hi,hj⟩ := u.arrival he
  have hh : active e (r+1) = insert i (active e r) := by
    ext
    rw [mem_insert,Events.mem,Events.mem,hj]
  have hn : i ∉ active e r := fun hv => hi (Events.mem.mp hv)
  simp [hh,sum_insert hn,add_comm]

theorem total_le (e : Events n) (h : Fin n → ℕ) (r : ℕ) (s : ℕ) (hs : s ≤ r) :
    total e h s ≤ maximum e h r := by
  induction hs with
  | refl =>
    cases s with
    | zero => simp [start]
    | succ s => exact le_max_right _ _
  | step _ ih => exact ih.trans (le_max_left _ _)

theorem upper (u : e.Sorted X) (hi : X.Integral h) (hr : r ≤ 2*n) :
    (total e h r : ℚ) ≤ X.peak := by
  by_cases hv : (active e r).Nonempty
  · obtain ⟨j,hj,hl⟩ := exists_max_image _ X.start hv
    have hs : active e r ⊆ X.live (X.start j) := by
      intro i ha
      have hm : X.Meet j i := u.meet.mpr ⟨r,hr,Events.mem.mp hj,Events.mem.mp ha⟩
      exact X.mem_live.mpr ⟨hl _ ha,hm.1⟩
    apply le_trans _ (X.load_le_peak (X.start j))
    simp only [Instance.load,total,hi _,Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  simpa [total,not_nonempty_iff_eq_empty.mp hv] using X.peak_nonneg

theorem upper_all (u : e.Sorted X) (hi : X.Integral h) (hr : r ≤ 2*n) :
    (maximum e h r : ℚ) ≤ X.peak := by
  induction r with
  | zero => simpa [maximum] using X.peak_nonneg
  | succ r ih =>
    rw [maximum,Nat.cast_max]
    exact max_le (ih (by omega)) (upper u hi hr)

theorem peak_eq (u : e.Sorted X) (hi : X.Integral h) :
    X.peak = ↑(maximum e h (2*n)) := by
  apply le_antisymm _ (upper_all u hi le_rfl)
  apply X.peak_le
  intro t
  by_cases ht : (X.live t).Nonempty
  · obtain ⟨i,hi',hv⟩ := exists_max_image _ (fun j => e.rank j true) ht
    have hs : X.live t ⊆ active e (e.rank i true+1) := by
      intro j hj
      have hm := X.meet_of_active (X.mem_live.mp hi') (X.mem_live.mp hj)
      exact Events.mem.mpr ⟨Nat.lt_succ_of_le (hv _ hj),(u _ _).mp hm.1⟩
    apply le_trans _ (Nat.cast_le.mpr (total_le e h _ _ (rank_lt e i true)))
    simp only [Instance.load,total,hi _,Nat.cast_sum]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  simp [Instance.load,not_nonempty_iff_eq_empty.mp ht]

end DSA.RAM.Peak
