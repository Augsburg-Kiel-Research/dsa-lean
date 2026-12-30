/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Actions
public import DSA.Hardness.CalendarStart

@[expose] public section

/-!
# Compiling the list of instructions

The first eight steps are the initialization table. Step 8+i executes
instruction i. The calendar ends with the final instruction, so the
default action used to define total functions creates no requests.
-/

namespace DSA.Hardness.Tests
open Finset

variable {m : ℕ} (l : Code m) (q U : ℕ) (hm : 0 < m) (hu : 6 ≤ U)

def action (l : Code m) (i : ℕ) : Act m := l[i]?.getD ⟨0,.normal⟩

theorem action_eq (i : ℕ) (hi : i < l.length) : action l i = l[i] := by
  simp [action, hi]

def compile : Calendar m where
  last := 7+l.length
  span n := if n < 8 then 1 else (action l (n-8)).span
  replace n a := if n < 8 then StartTable.replace n a else decide (a = (action l (n-8)).role)
  delay n _ x := if n < 8 then 0 else (action l (n-8)).delay q x
  height n a x := if n < 8 then StartTable.height U n a else (action l (n-8)).height U x
  duration n := by
    split
    · decide
    · exact Act.duration _ hm
  initial a := StartTable.initial a
  instant := rfl
  early n a x := by
    by_cases h : n < 8
    · simp [h]
    · simpa only [ite_eq_right h] using (action l (n-8)).early q x
  pos n a x := by
    split
    · have := StartTable.bounds U n a
      omega
    · have := (action l (n-8)).bounds U x
      omega

@[simp] theorem compile_last : (compile l q U hm hu).last = 7+l.length := rfl

@[simp] theorem compile_span (i : ℕ) :
    (compile l q U hm hu).span (8+i) = (action l i).span := by
  simp [compile]

@[simp] theorem compile_replace (i : ℕ) (a : Fin 4) :
    (compile l q U hm hu).replace (8+i) a = decide (a = (action l i).role) := by
  simp [compile]

@[simp] theorem compile_delay (i : ℕ) (a : Fin 4) (x : Fin m) :
    (compile l q U hm hu).delay (8+i) a x = (action l i).delay q x := by
  simp [compile]

@[simp] theorem compile_height (i : ℕ) (a : Fin 4) (x : Fin m) :
    (compile l q U hm hu).height (8+i) a x = (action l i).height U x := by
  simp [compile]

theorem compile_bounds (i : (compile l q U hm hu).Job) :
    U-1 ≤ (compile l q U hm hu).tape.height i ∧
      (compile l q U hm hu).tape.height i ≤ U+1 := by
  let C := compile l q U hm hu
  have aux (n : ℕ) (a : Fin 4) (x : Fin m) :
      U-1 ≤ C.height n a x ∧ C.height n a x ≤ U+1 := by
    by_cases h : n < 8
    · simpa [C, compile, h] using StartTable.bounds U n a
    · simpa [C, compile, h] using (action l (n-8)).bounds U x
  exact aux (C.step i) (C.role i) (C.rank i)

theorem compile_prepared : (compile l q U hm hu).Prepared U := by
  refine ⟨hu, by simp, fun i => (compile_bounds l q U hm hu i).1, ?_, ?_, ?_⟩
  · intro n hn
    funext a
    simp [compile, hn]
  · intro n hn a x
    simp [compile, hn]
  · intro n hn _
    by_cases h : n < 8
    · simpa [compile, h] using StartTable.single_update hn h
    · refine ⟨(action l (n-8)).role, ?_, ?_⟩
      · simp [compile, h]
      · intro a ha
        simpa [compile, h] using ha

theorem compile_jobs : Fintype.card (compile l q U hm hu).Job = (14+l.length)*m := by
  let C := compile l q U hm hu
  have hlast : C.last+1 = 8+l.length := by simp [C]; omega
  have start : (∑ n ∈ range 8, (univ.filter (fun a => C.replace n a = true)).card) = 14 := by
    refine Eq.trans (sum_congr rfl ?_) StartTable.count
    intro n hn
    rw [(compile_prepared l q U hm hu).init n (mem_range.mp hn)]
  have later (i : ℕ) : univ.filter (fun a => C.replace (8+i) a = true) =
      {(action l i).role} := by
    ext a
    simp [C]
  rw [C.job_card, hlast, sum_range_add, start]
  simp only [later, card_singleton, ← card_eq_sum_ones, card_range]

private theorem action_sum :
    (∑ i ∈ range l.length, (action l i).span) = (l.map Act.span).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.length_cons, sum_range_succ']
    have step (i : ℕ) : action (s :: l) (i+1) = action l i := by
      simp [action]
    simp only [step, ih, List.map_cons, List.sum_cons]
    rw [Nat.add_comm]
    rfl

theorem compile_slots : (compile l q U hm hu).tape.T + 1 = 8+(l.map Act.span).sum := by
  let C := compile l q U hm hu
  have hlast : C.last+1 = 8+l.length := by simp [C]; omega
  have start : (∑ n ∈ range 8, C.span n) = 8 := by
    rw [sum_const_nat (m := 1) (fun n hn => by simp [C, compile, mem_range.mp hn]), card_range]
  change C.checkpoint C.last + 1 = _
  rw [C.checkpoint_succ, Calendar.time, hlast, sum_range_add, start]
  simp only [C, compile_span, action_sum]

end DSA.Hardness.Tests
