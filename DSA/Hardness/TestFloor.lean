/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TestPeak

@[expose] public section

/-!
# Unused capacity in the testing suffix

The initialization and every comparison release at most one unit per
rank in total. In a long step, the lower load bound at the lighter
endpoint holds throughout the step. Thus at most m single-slot unit
requests suffice to fill any slot of the test calendar to its peak.
-/

namespace DSA.Hardness
open Finset

namespace Calendar

variable {m K b : ℕ} (C : Calendar m)

private theorem slot_floor (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (hd : d < C.span (n+1))
    (simple : C.Simple n)
    (floor : ∀ j, j ≤ C.last → K ≤ (∑ a, ∑ x, C.tape.height (C.current j a x)) + b) :
    K ≤ (∑ i ∈ C.tape.input.live (C.time (n+1)+d : ℕ), C.tape.height i) + b := by
  rcases simple with instant | grows | shrinks
  · have eq := C.checkpoint_succ (n+1)
    rw [C.time_succ (n+1)] at eq
    rw [show C.time (n+1)+d = C.checkpoint (n+1) by omega, C.live_sum (n+1) hn]
    exact floor _ hn
  · rw [C.during_sum n hn d hd]
    refine le_trans (floor n (by omega)) (Nat.add_le_add_right ?_ _)
    refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
    unfold during
    split
    · exact grows a x
    · exact le_rfl
  · rw [C.during_sum n hn d hd]
    refine le_trans (floor _ hn) (Nat.add_le_add_right ?_ _)
    refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
    unfold during
    split
    · exact le_rfl
    · exact shrinks a x

theorem floor_of_simple (single : ∀ n, n+1 ≤ C.last → C.Simple n)
    (floor : ∀ n, n ≤ C.last → K ≤ (∑ a, ∑ x, C.tape.height (C.current n a x)) + b)
    (t : ℕ) (ht : t ≤ C.tape.T) : (K : ℚ) ≤ C.tape.input.load t + b := by
  rw [C.tape.load_nat, ← Nat.cast_add, Nat.cast_le]
  rcases C.locate t ht with rfl | ⟨n,hn,d,hd,rfl⟩
  · rw [C.live_sum 0 (Nat.zero_le _)]
    exact floor _ (Nat.zero_le _)
  · exact C.slot_floor n hn d hd (single n hn) floor

end Calendar

namespace Tests

variable {m : ℕ} (l : Code m) (q U : ℕ) (hm : 0 < m) (hu : 6 ≤ U)

private theorem initial_floor (hu : 6 ≤ U) (n : ℕ) :
    4*U ≤ (∑ a, StartTable.height U n a) + 1 := by
  rw [Fin.sum_univ_four]
  simp [StartTable.height]
  split_ifs <;> omega

theorem compile_mass_floor (hb : LevelBound U l) :
    let C := compile l q U hm hu
    ∀ n, n ≤ C.last → m*(4*U) ≤ (∑ a, ∑ x, C.tape.height (C.current n a x)) + m := by
  intro C n hn
  by_cases early : n < 8
  · rw [initial_mass l q U hm hu early]
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left m (initial_floor U hu n)
  obtain ⟨i,rfl⟩ : ∃ i, n = 7+(i+1) := ⟨n-8,by omega⟩
  have hi : i < 0+l.length := by
    rw [compile_last] at hn
    omega
  exact ((hb _ 0 (level_along l q U hm hu) (level_zero l q U hm hu)).2 i
    (Nat.zero_le _) hi).2.2

theorem compile_floor (hb : LevelBound U l) (t : ℕ) (ht : t ≤ (compile l q U hm hu).tape.T) :
    ((m*(4*U) : ℕ) : ℚ) ≤ (compile l q U hm hu).tape.input.load t + m :=
  Calendar.floor_of_simple _ (compile_simple l q U hm hu hb)
    (compile_mass_floor l q U hm hu hb) t ht

theorem program_floor {m q U : ℕ} {v W : Fin 3 → Fin m → Fin q}
    (h : Lists v W) (L : ℕ) (hm : 0 < m) (hu : 6 ≤ U)
    (t : ℕ) (ht : t ≤ (compile (program v W L) q U hm hu).tape.T) :
    ((m*(4*U) : ℕ) : ℚ) ≤ (compile (program v W L) q U hm hu).tape.input.load t + m :=
  compile_floor _ q U hm hu (program_bound h L hu) t ht

end Tests
end DSA.Hardness
