/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompileLevels
public import DSA.Hardness.TwoCompileCounts
public import DSA.Hardness.TestFloor
public import DSA.Hardness.TwoProgram

@[expose] public section

/-!
# Peak and slack in the two-height suffix

Every slot of the initial swaps has at most one free unit per rank.
At later steps the endpoint loads bound all intermediate loads because
all rank changes in a step are in the same direction.
-/

namespace DSA.Hardness.Two
open Finset

variable {m : ℕ}

theorem initial_mass (l : List (Change m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
    {n : ℕ} (hn : n < 17) :
    let C := compile l q h hm hh
    (∑ a, ∑ x, C.tape.height (C.current n a x)) = m*(∑ a, SwapTable.height h n a) := by
  intro C
  rw [mul_sum]
  apply Fintype.sum_congr
  intro a
  rw [sum_const_nat (m := SwapTable.height h n a)
    (fun x _ => initial_height l q h hm hh hn a x), card_univ, Fintype.card_fin]

private theorem initial_floor (h n : ℕ) :
    4*h+2 ≤ (∑ a, SwapTable.height h n a) + 1 := by
  rw [Fin.sum_univ_four]
  simp [SwapTable.height,SwapTable.bonus]
  split_ifs <;> omega

section

variable (G : List (Gate m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
    (hv : ∀ b ∈ G, Gate.Valid b) (hb : ∀ b ∈ G, Gate.Balanced b)
include hv hb

theorem gates_simple :
    let C := compile (steps G) q h hm hh
    ∀ n, n+1 ≤ C.last → C.Simple n := by
  intro C n hn
  by_cases early : n < 16
  · left
    simp [C,compile,show n+1 < 17 by omega]
  obtain ⟨i,rfl⟩ : ∃ i, n = 16+i := ⟨n-16,by omega⟩
  have hi : i < (steps G).length := by rw [compile_last] at hn; omega
  exact Or.inr (level_bounds G q h hm hh hv hb i hi).1

theorem gates_mass :
    let C := compile (steps G) q h hm hh
    ∀ n, n ≤ C.last →
      (∑ a, ∑ x, C.tape.height (C.current n a x)) ≤ m*(4*h+2) ∧
        m*(4*h+2) ≤ (∑ a, ∑ x, C.tape.height (C.current n a x)) + m := by
  intro C n hn
  by_cases early : n < 17
  · rw [initial_mass (steps G) q h hm hh early]
    refine ⟨Nat.mul_le_mul_left m (SwapTable.total h n),?_⟩
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left m (initial_floor h n)
  obtain ⟨i,rfl⟩ : ∃ i, n = 16+(i+1) := ⟨n-17,by omega⟩
  have hi : i < (steps G).length := by rw [compile_last] at hn; omega
  have b := (level_bounds G q h hm hh hv hb i hi).2
  exact ⟨b.1, b.2.1⟩

theorem gates_peak :
    (compile (steps G) q h hm hh).tape.input.peak = ((m*(4*h+2) : ℕ) : ℚ) := by
  apply Calendar.peak_of_simple _ (gates_simple G q h hm hh hv hb)
    (fun n hn => (gates_mass G q h hm hh hv hb n hn).1)
  rw [initial_mass _ q h hm hh (n := 0) (by decide)]
  exact congrArg (m * ·) (SwapTable.full h 0)

theorem gates_floor (t : ℕ) (ht : t ≤ (compile (steps G) q h hm hh).tape.T) :
    ((m*(4*h+2) : ℕ) : ℚ) ≤ (compile (steps G) q h hm hh).tape.input.load t + m :=
  Calendar.floor_of_simple _ (gates_simple G q h hm hh hv hb)
    (fun n hn => (gates_mass G q h hm hh hv hb n hn).2) t ht

end

variable {q h : ℕ} {v W : Fin 3 → Fin m → Fin q}

theorem program_peak (hw : Lists v W) (L : ℕ) (hm : 0 < m) (hh : 3 ≤ h) :
    (compile (steps (program v W L)) q h hm hh).tape.input.peak =
      ((m*(4*h+2) : ℕ) : ℚ) :=
  gates_peak _ q h hm hh (program_valid v W L) (program_balanced hw L)

theorem program_floor (hw : Lists v W) (L : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
    (t : ℕ) (ht : t ≤ (compile (steps (program v W L)) q h hm hh).tape.T) :
    ((m*(4*h+2) : ℕ) : ℚ) ≤
      (compile (steps (program v W L)) q h hm hh).tape.input.load t + m :=
  gates_floor _ q h hm hh (program_valid v W L) (program_balanced hw L) t ht

/-- Every even checkpoint is full, including the eight completed swaps. -/
theorem program_full (hw : Lists v W) (L : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
    (n : ℕ) (hn : n ≤ (compile (steps (program v W L)) q h hm hh).last)
    (even : n%2 = 0) :
    let C := compile (steps (program v W L)) q h hm hh
    (∑ i ∈ C.tape.input.live (C.checkpoint n), C.tape.height i) = m*(4*h+2) := by
  intro C
  rw [C.live_sum n hn]
  by_cases early : n < 17
  · rw [initial_mass _ q h hm hh early]
    obtain ⟨j,rfl⟩ : ∃ j, n = 2*j := ⟨n/2, by omega⟩
    rw [SwapTable.full]
  obtain ⟨i,rfl⟩ : ∃ i, n = 16+(i+1) := ⟨n-17,by omega⟩
  have hi : i < (steps (program v W L)).length := by rw [compile_last] at hn; omega
  exact (level_bounds _ q h hm hh (program_valid v W L)
    (program_balanced hw L) i hi).2.2.2 (by omega)

end DSA.Hardness.Two
