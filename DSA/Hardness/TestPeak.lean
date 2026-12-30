/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TestPeakCode
public import DSA.Hardness.Measurements
public import DSA.Hardness.CalendarLoads

@[expose] public section

/-!
# Peak of the timed tests

Initialization attains the claimed load in slot zero. Each later
comparison or class switch starts at normal heights. At each step
lasting longer than one slot the direction of change is common to
all ranks. Hence the checkpoint calculation bounds every slot.
-/

namespace DSA.Hardness.Tests
open Finset

variable {m : ℕ} (l : Code m) (q U : ℕ) (hm : 0 < m) (hu : 6 ≤ U)

theorem initial_mass {n : ℕ} (hn : n < 8) :
    let C := compile l q U hm hu
    (∑ a, ∑ x, C.tape.height (C.current n a x)) = m*(∑ a, StartTable.height U n a) := by
  intro C
  rw [mul_sum]
  apply Fintype.sum_congr
  intro a
  rw [sum_const_nat (m := StartTable.height U n a)
    (fun x _ => (compile_prepared l q U hm hu).initial_height hn a x),
    card_univ, Fintype.card_fin]

theorem compile_simple (hb : LevelBound U l) :
    let C := compile l q U hm hu
    ∀ n, n+1 ≤ C.last → C.Simple n := by
  intro C n hn
  by_cases early : n < 7
  · left
    simp [C, compile, show n+1 < 8 by omega]
  obtain ⟨i,rfl⟩ : ∃ i, n = 7+i := ⟨n-7,by omega⟩
  have hi : i < 0+l.length := by
    rw [compile_last] at hn
    omega
  have h := (hb _ 0 (level_along l q U hm hu) (level_zero l q U hm hu)).2 i
    (Nat.zero_le _) hi
  exact Or.inr h.1

theorem compile_mass_bound (hb : LevelBound U l) :
    let C := compile l q U hm hu
    ∀ n, n ≤ C.last → (∑ a, ∑ x, C.tape.height (C.current n a x)) ≤ m*(4*U) := by
  intro C n hn
  by_cases early : n < 8
  · rw [initial_mass l q U hm hu early]
    exact Nat.mul_le_mul_left m (StartTable.total hu n)
  obtain ⟨i,rfl⟩ : ∃ i, n = 7+(i+1) := ⟨n-8,by omega⟩
  have hi : i < 0+l.length := by
    rw [compile_last] at hn
    omega
  exact ((hb _ 0 (level_along l q U hm hu) (level_zero l q U hm hu)).2 i
    (Nat.zero_le _) hi).2.1

theorem compile_peak (hb : LevelBound U l) :
    (compile l q U hm hu).tape.input.peak = ((m*(4*U) : ℕ) : ℚ) := by
  apply Calendar.peak_of_simple _ (compile_simple l q U hm hu hb)
    (compile_mass_bound l q U hm hu hb)
  rw [initial_mass l q U hm hu (n := 0) (by decide), StartTable.full hu (by decide : 0 < 4)]

theorem program_peak {m q U : ℕ} {v W : Fin 3 → Fin m → Fin q}
    (h : Lists v W) (L : ℕ) (hm : 0 < m) (hu : 6 ≤ U) :
    (compile (program v W L) q U hm hu).tape.input.peak = ((m*(4*U) : ℕ) : ℚ) :=
  compile_peak _ q U hm hu (program_bound h L hu)

end DSA.Hardness.Tests
