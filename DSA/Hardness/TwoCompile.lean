/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Two
public import DSA.Hardness.SwapTable
public import DSA.Hardness.Along
public import DSA.Hardness.CalendarLoads

@[expose] public section

/-!
# Compiling the two-height test calendar

The first seventeen checkpoints initialize the four roles. Instruction
i is carried out at step 17+i. A class change takes two slots, while a
rank-ordered change takes one slot for each rank.
-/

namespace DSA.Hardness.Two
open Finset
open Tests (Along)

theorem Change.early {m : ℕ} (s : Change m) (q : ℕ) (x : Fin m) :
    s.delay q x < s.span := by
  by_cases hc : s.byClass
  · simpa only [delay,span,ite_eq_left hc] using
      (show Tests.shift q s.role x < 2 from Tests.Act.early ⟨s.role,.change⟩ q x)
  · simpa only [delay,span,ite_eq_right hc] using
      (show Tests.ordinary s.role x < m from Tests.Act.early ⟨s.role,.normal⟩ q x)

theorem Change.duration {m : ℕ} (s : Change m) (hm : 0 < m) : 0 < s.span := by
  unfold span
  split <;> omega

variable {m : ℕ} (l : List (Change m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h)

def action (l : List (Change m)) (i : ℕ) : Change m := l[i]?.getD ⟨0,fun _ => 0,false⟩

theorem action_eq (i : ℕ) (hi : i < l.length) : action l i = l[i] := by
  simp [action, hi]

def compile : Calendar m where
  last := 16+l.length
  span n := if n < 17 then 1 else (action l (n-17)).span
  replace n a := if n < 17 then SwapTable.replace n a else decide (a = (action l (n-17)).role)
  delay n _ x := if n < 17 then 0 else (action l (n-17)).delay q x
  height n a x := if n < 17 then SwapTable.height h n a else (action l (n-17)).height h x
  duration n := by
    split
    · decide
    · exact Change.duration _ hm
  initial a := SwapTable.initial a
  instant := rfl
  early n a x := by
    by_cases hn : n < 17
    · simp [hn]
    · simpa only [ite_eq_right hn] using (action l (n-17)).early q x
  pos n a x := by
    split
    · have := SwapTable.bounds h n a
      omega
    · exact Nat.add_pos_left (by omega) _

@[simp] theorem compile_last : (compile l q h hm hh).last = 16+l.length := rfl

@[simp] theorem compile_span (i : ℕ) :
    (compile l q h hm hh).span (17+i) = (action l i).span := by
  simp [compile]

@[simp] theorem compile_replace (i : ℕ) (a : Fin 4) :
    (compile l q h hm hh).replace (17+i) a = decide (a = (action l i).role) := by
  simp [compile]

@[simp] theorem compile_delay (i : ℕ) (a : Fin 4) (x : Fin m) :
    (compile l q h hm hh).delay (17+i) a x = (action l i).delay q x := by
  simp [compile]

@[simp] theorem compile_height (i : ℕ) (a : Fin 4) (x : Fin m) :
    (compile l q h hm hh).height (17+i) a x = (action l i).height h x := by
  simp [compile]

theorem compile_jobs : Fintype.card (compile l q h hm hh).Job = (20+l.length)*m := by
  let C := compile l q h hm hh
  have hlast : C.last+1 = 17+l.length := by simp [C]; omega
  have start : (∑ n ∈ range 17, (univ.filter (fun a => C.replace n a = true)).card) = 20 := by
    refine Eq.trans (sum_congr rfl ?_) SwapTable.count
    intro n hn
    simp [C, compile, mem_range.mp hn]
  have later (i : ℕ) : univ.filter (fun a => C.replace (17+i) a = true) =
      {(action l i).role} := by
    ext a
    simp [C]
  rw [C.job_card, hlast, sum_range_add, start]
  simp only [later, card_singleton, ← card_eq_sum_ones, card_range]

private theorem action_sum :
    (∑ i ∈ range l.length, (action l i).span) = (l.map Change.span).sum := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.length_cons, sum_range_succ']
    have step (i : ℕ) : action (s :: l) (i+1) = action l i := by
      simp [action]
    simp only [step, ih, List.map_cons, List.sum_cons]
    rw [Nat.add_comm]
    rfl

theorem compile_slots : (compile l q h hm hh).tape.T + 1 = 17+(l.map Change.span).sum := by
  let C := compile l q h hm hh
  have hlast : C.last+1 = 17+l.length := by simp [C]; omega
  have start : (∑ n ∈ range 17, C.span n) = 17 := by
    rw [sum_const_nat (m := 1) (fun n hn => by simp [C, compile, mem_range.mp hn]), card_range]
  change C.checkpoint C.last + 1 = _
  rw [C.checkpoint_succ, Calendar.time, hlast, sum_range_add, start]
  simp only [C, compile_span, action_sum]


theorem initial_height {n : ℕ} (hn : n < 17) (a : Fin 4) (x : Fin m) :
    let C := compile l q h hm hh
    C.tape.height (C.current n a x) = SwapTable.height h n a := by
  let C := compile l q h hm hh
  change C.tape.height (C.current n a x) = _
  have init (j : ℕ) (hj : j < 17) (hr : C.replace j a = true) :
      C.tape.height (C.current j a x) = SwapTable.height h j a := by
    have ht : j ≤ C.last := by rw [compile_last]; omega
    change C.height (C.step (C.current j a x)) (C.role _) (C.rank _) = _
    rw [C.current_eq _ ht _ _ hr, C.role_current, C.rank_current]
    simp [C,compile,hj]
  induction n with
  | zero => exact init 0 hn (C.initial a)
  | succ n ih =>
    cases he : C.replace (n+1) a with
    | true => exact init _ hn he
    | false =>
      rw [C.current_stay n a x he, ih (by omega)]
      have hr : SwapTable.replace (n+1) a = false := by simpa [C,compile,hn] using he
      exact (SwapTable.unchanged h n a hr).1.symm

def level (n : ℕ) (a : Fin 4) (x : Fin m) : ℕ :=
  let C := compile l q h hm hh
  C.tape.height (C.current (16+n) a x)

theorem level_zero : level l q h hm hh 0 = fun a _ => SwapTable.base h a := by
  funext a x
  exact (initial_height l q h hm hh (n := 16) (by decide) a x).trans
    (SwapTable.height_end h a)

private theorem instruction {n : ℕ} {s : Change m} (hs : l[n]? = some s) :
    n < l.length ∧ action l n = s := by
  obtain ⟨hn,e⟩ := List.getElem?_eq_some_iff.mp hs
  exact ⟨hn,(action_eq l n hn).trans e⟩

theorem level_along :
    Along (fun n (s : Change m) => ∀ a x, level l q h hm hh (n+1) a x =
      if a = s.role then s.height h x else level l q h hm hh n a x) 0 l := by
  intro n s hs a x
  rw [Nat.zero_add]
  obtain ⟨hn,e⟩ := instruction l hs
  let C := compile l q h hm hh
  have ht : 16+n+1 ≤ C.last := by rw [compile_last]; omega
  have repl : C.replace (16+n+1) a = decide (a = s.role) := by
    rw [show 16+n+1 = 17+n by omega, compile_replace, e]
  change C.tape.height (C.current (16+n+1) a x) =
    if a = s.role then s.height h x else C.tape.height (C.current (16+n) a x)
  split
  · rename_i ha
    have hr : C.replace (16+n+1) a = true := by rw [repl]; exact decide_eq_true ha
    change C.height (C.step (C.current (16+n+1) a x)) (C.role _) (C.rank _) = _
    rw [C.current_eq _ ht _ _ hr, C.role_current, C.rank_current,
      show 16+n+1 = 17+n by omega, compile_height, e]
  · rename_i ha
    rw [C.current_stay (16+n) a x (by simp [repl,ha])]

end DSA.Hardness.Two
