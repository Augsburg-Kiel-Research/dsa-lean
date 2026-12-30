/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompile

@[expose] public section

/-!
# Dimensions and heights of the two-height suffix

Every comparison gives six changes, every link two. Counting their
lengths or durations uses the same additive formula for the program.
-/

namespace DSA.Hardness.Two
open Tests (Bit)

variable {m q : ℕ}

private theorem six_bound (a b : Fin 4) (f g : Bit m) (x : Fin m) :
    ∀ s ∈ six a b f g, s.delta x ≤ 1 := by
  simp [six, f.bound x]

theorem Gate.bound (b : Gate m) (x : Fin m) : ∀ s ∈ b.steps, s.delta x ≤ 1 := by
  cases b with
  | link => simp [Gate.steps, switch]
  | check a b f g =>
    simp only [Gate.steps]
    split <;> exact six_bound _ _ _ _ _

theorem compile_bounds (G : List (Gate m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
    (i : (compile (steps G) q h hm hh).Job) :
    h ≤ (compile (steps G) q h hm hh).tape.height i ∧
      (compile (steps G) q h hm hh).tape.height i ≤ h+1 := by
  let C := compile (steps G) q h hm hh
  let n := C.step i
  have hn : n ≤ C.last := C.step_le i
  change h ≤ C.height n (C.role i) (C.rank i) ∧ C.height n (C.role i) (C.rank i) ≤ h+1
  by_cases ht : n < 17
  · simpa only [C,compile,ite_eq_left ht] using SwapTable.bounds h n (C.role i)
  · rw [compile_last] at hn
    have hl : n-17 < (steps G).length := by omega
    have hs : action (steps G) (n-17) ∈ steps G := by
      rw [action_eq _ _ hl]
      exact List.getElem_mem hl
    obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hs
    have hd := b.bound (C.rank i) _ hb
    simp only [C,compile,ite_eq_right ht, Change.height]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hd _⟩

private theorem program_count (v W : Fin 3 → Fin m → Fin q) (L : ℕ)
    (c : List (Gate m) → ℕ) (x y : ℕ)
    (add : ∀ l r, c (l ++ r) = c l + c r)
    (test : ∀ a b f g, c [.check a b f g] = x)
    (link : c [.link] = y) :
    c (program v W L) = 14*L*x + 2*y := by
  have empty : c [] = 0 := by
    have e := add [] []
    simp at e
    exact e
  have loop (l : List ℕ) (f : ℕ → List (Gate m)) (z : ℕ)
      (hf : ∀ j, c (f j) = z) : c (l.flatMap f) = l.length * z := by
    induction l with
    | nil => simp [empty]
    | cons j l ih =>
      rw [List.flatMap_cons,add,hf,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  have count (f : ℕ → Gate m) (hf : ∀ j, c [f j] = x) :
      c ((List.range L).map f) = L*x := by
    have eq (l : List ℕ) : l.flatMap (fun j => [f j]) = l.map f := by
      induction l with
      | nil => rfl
      | cons j l ih => simp [ih]
    rw [← eq, loop _ _ x hf,List.length_range]
  have en (a b : Fin 4) : c (enter m L a b) = L*x :=
    count _ (fun j => test _ _ _ _)
  have ex (a b : Fin 4) : c (leave m L a b) = L*x :=
    count _ (fun j => test _ _ _ _)
  have values (g : Fin 3) (j : ℕ) : c (both v W g j) = x+x := by
    unfold both
    exact (add [_] [_]).trans (congrArg₂ Nat.add (test _ _ _ _) (test _ _ _ _))
  have ph (g : Fin 3) : c (phase v W L g) = 4*L*x := by
    rw [phase, add, add, en, ex, loop _ _ (x+x) (fun j => values g _), List.length_range]
    ring
  simp only [program,add,en,ph,link,ex]
  ring

variable (v W : Fin 3 → Fin m → Fin q) (L h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)

@[simp] theorem length_program : (steps (program v W L)).length = 84*L+4 := by
  refine (program_count v W L (fun G => (steps G).length) 6 2 ?_ ?_ rfl).trans (by ring)
  · simp [steps]
  · intro a b f g
    simp only [steps,List.flatMap_cons,List.flatMap_nil,List.append_nil,Gate.steps]
    split <;> rfl

@[simp] theorem span_program :
    ((steps (program v W L)).map Change.span).sum = 84*L*m+8 := by
  refine (program_count v W L (fun G => ((steps G).map Change.span).sum) (6*m) 4
    ?_ ?_ rfl).trans (by ring)
  · simp [steps]
  · intro a b f g
    simp only [steps,List.flatMap_cons,List.flatMap_nil,List.append_nil,Gate.steps]
    split <;> simp [six, Change.span] <;> omega

theorem program_jobs :
    Fintype.card (compile (steps (program v W L)) q h hm hh).Job = (84*L+24)*m := by
  rw [compile_jobs,length_program]
  exact congrArg (· * m) (by omega)

theorem program_slots :
    (compile (steps (program v W L)) q h hm hh).tape.T + 1 = 84*L*m+25 := by
  rw [compile_slots,span_program]
  omega

theorem program_checkpoints :
    (compile (steps (program v W L)) q h hm hh).last + 1 = 84*L+21 := by
  rw [compile_last,length_program]
  omega

end DSA.Hardness.Two
