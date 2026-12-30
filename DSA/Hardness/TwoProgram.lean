/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Two
public import DSA.Hardness.TestPeakCode

@[expose] public section

/-!
# Relating the two programs

Forgetting the implementation of each comparison gives exactly the
original sequence of logical tests, including their order within each
coordinate. In a real execution the two programs have different clocks.
-/

namespace DSA.Hardness.Two
open Tests

variable {m q : ℕ} (v W : Fin 3 → Fin m → Fin q)

theorem code_enter (m L : ℕ) (a b : Fin 4) :
    code (Two.enter m L a b) = Tests.enter m L a b := by
  simp [code,Two.enter,Tests.enter,List.flatMap_map,Gate.code]

theorem code_leave (m L : ℕ) (a b : Fin 4) :
    code (Two.leave m L a b) = Tests.leave m L a b := by
  simp [code,Two.leave,Tests.leave,List.flatMap_map,Gate.code]

theorem code_append (l r : List (Gate m)) : code (l++r) = code l ++ code r :=
  List.flatMap_append

theorem code_both (g : Fin 3) (j : ℕ) :
    code (Two.both v W g j) = Tests.both v W g j := by
  simp [code,Two.both,Tests.both,Gate.code]

theorem code_phase (L : ℕ) (g : Fin 3) :
    code (Two.phase v W L g) = Tests.phase v W L g := by
  rw [Two.phase,Tests.phase,code_append,code_append,code_enter,code_leave]
  have e : code ((List.range L).flatMap (fun j => Two.both v W g (L-(j+1)))) =
      Tests.values v W L g := by
    unfold code Tests.values
    rw [List.flatMap_assoc]
    congr 1
  rw [e]

theorem code_program (L : ℕ) :
    code (Two.program v W L) = Tests.program v W L := by
  simp only [Two.program, Tests.program, code_append,code_enter,code_leave,code_phase,
    show code ([.link] : List (Gate m)) = sync m by rfl]


theorem program_valid (L : ℕ) :
    ∀ b ∈ Two.program v W L, Gate.Valid b := by
  simp only [Two.program,Two.phase,Two.both,Two.enter,Two.leave,List.forall_mem_append,
    List.forall_mem_flatMap,List.forall_mem_cons,List.forall_mem_map]
  simp [Gate.Valid]

theorem program_balanced {v W : Fin 3 → Fin m → Fin q} (hw : Lists v W) (L : ℕ) :
    ∀ b ∈ Two.program v W L, Gate.Balanced b := by
  simp only [Two.program,Two.phase,Two.both,Two.enter,Two.leave,List.forall_mem_append,
    List.forall_mem_flatMap,List.forall_mem_cons,List.forall_mem_map]
  simp [Gate.Balanced,report_balance hw]

end DSA.Hardness.Two
