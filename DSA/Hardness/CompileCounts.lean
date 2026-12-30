/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Compile

@[expose] public section

/-!
# Exact dimensions of the matching tests

Each bit comparison uses four ordinary changes of m slots each.
The two switches between coordinates each use two class changes,
of two slots each. Initialization adds eight slots and 14 batches.
-/

namespace DSA.Hardness.Tests

variable {m q : ℕ}

@[simp] theorem length_test (a b : Fin 4) (f g : Bit m) :
    (test a b f g).length = 4 := rfl

@[simp] theorem length_sync (m : ℕ) : (sync m).length = 2 := rfl

@[simp] theorem length_enter (m L : ℕ) (a b : Fin 4) :
    (enter m L a b).length = 4*L := by
  simp [enter, List.length_flatMap, List.map_const', Nat.mul_comm]

@[simp] theorem length_leave (m L : ℕ) (a b : Fin 4) :
    (leave m L a b).length = 4*L := by
  simp [leave, List.length_flatMap, List.map_const', Nat.mul_comm]

variable (v W : Fin 3 → Fin m → Fin q)

@[simp] theorem length_both (g : Fin 3) (j : ℕ) :
    (both v W g j).length = 8 := by simp [both]

@[simp] theorem length_values (L : ℕ) (g : Fin 3) :
    (values v W L g).length = 8*L := by
  simp [values, List.length_flatMap, List.map_const', Nat.mul_comm]

@[simp] theorem length_phase (L : ℕ) (g : Fin 3) :
    (phase v W L g).length = 16*L := by
  simp [phase]
  omega

@[simp] theorem length_program (L : ℕ) :
    (program v W L).length = 56*L+4 := by
  simp [program]
  omega

@[simp] theorem span_test (a b : Fin 4) (f g : Bit m) :
    ((test a b f g).map Act.span).sum = 4*m := by
  simp [test, Act.span]
  omega

@[simp] theorem span_sync (m : ℕ) : ((sync m).map Act.span).sum = 4 := rfl

private theorem span_loop (L c : ℕ) (f : ℕ → Code m)
    (h : ∀ i, ((f i).map Act.span).sum = c) :
    (((List.range L).flatMap f).map Act.span).sum = L*c := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ih]
    simp [h, Nat.succ_mul]

@[simp] theorem span_enter (m L : ℕ) (a b : Fin 4) :
    ((enter m L a b).map Act.span).sum = 4*L*m := by
  unfold enter
  rw [span_loop L (4*m) _ (by intro i; simp), ← Nat.mul_assoc, Nat.mul_comm L 4]

@[simp] theorem span_leave (m L : ℕ) (a b : Fin 4) :
    ((leave m L a b).map Act.span).sum = 4*L*m := by
  unfold leave
  rw [span_loop L (4*m) _ (by intro i; simp), ← Nat.mul_assoc, Nat.mul_comm L 4]

@[simp] theorem span_both (g : Fin 3) (j : ℕ) :
    ((both v W g j).map Act.span).sum = 8*m := by
  simp [both]
  omega

@[simp] theorem span_values (L : ℕ) (g : Fin 3) :
    ((values v W L g).map Act.span).sum = 8*L*m := by
  unfold values
  rw [span_loop L (8*m) _ (by intro i; simp), ← Nat.mul_assoc, Nat.mul_comm L 8]

@[simp] theorem span_phase (L : ℕ) (g : Fin 3) :
    ((phase v W L g).map Act.span).sum = 16*L*m := by
  simp [phase, Nat.mul_assoc]
  omega

@[simp] theorem span_program (L : ℕ) :
    ((program v W L).map Act.span).sum = 56*L*m+8 := by
  simp [program, Nat.mul_assoc]
  omega

variable (L U : ℕ) (hm : 0 < m) (hu : 6 ≤ U)

theorem program_jobs :
    Fintype.card (compile (program v W L) q U hm hu).Job = (56*L+18)*m := by
  rw [compile_jobs, length_program]
  exact congrArg (· * m) (by omega)

theorem program_slots :
    (compile (program v W L) q U hm hu).tape.T + 1 = 56*L*m+16 := by
  rw [compile_slots, span_program]
  omega

theorem program_checkpoints :
    (compile (program v W L) q U hm hu).last + 1 = 56*L+12 := by
  rw [compile_last, length_program]
  omega

theorem program_later :
    (compile (program v W L) q U hm hu).last - 3 = 56*L+8 := by
  rw [compile_last, length_program]
  omega

end DSA.Hardness.Tests
