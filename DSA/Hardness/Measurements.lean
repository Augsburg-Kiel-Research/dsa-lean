/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Reading
public import DSA.Hardness.Compile
public import DSA.Hardness.Along

@[expose] public section

/-!
# From calendar readings to the instruction sequence

Index zero of the sequence is checkpoint seven, the last initialization
checkpoint. Each further step replaces a single role. Its new heights
and event delays are given by the corresponding instruction.
-/

namespace DSA.Hardness.Tests

variable {m : ℕ} (l : Code m) (q U : ℕ) (hm : 0 < m) (hu : 6 ≤ U)

/-- The height of the current request after n instructions. -/
def level (n : ℕ) (a : Fin 4) (x : Fin m) : ℕ :=
  let C := compile l q U hm hu
  C.tape.height (C.current (7+n) a x)

theorem level_zero : level l q U hm hu 0 = fun _ _ => U := by
  funext a x
  exact ((compile_prepared l q U hm hu).initial_height
    (n := 7) (by decide) a x).trans (StartTable.normal U le_rfl a).1

private theorem instruction {n : ℕ} {s : Act m} (hs : l[n]? = some s) :
    n < l.length ∧ action l n = s := by
  obtain ⟨hn,e⟩ := List.getElem?_eq_some_iff.mp hs
  exact ⟨hn,(action_eq l n hn).trans e⟩

theorem level_along :
    Along (fun n (s : Act m) => ∀ a x, level l q U hm hu (n+1) a x =
      if a = s.role then s.height U x else level l q U hm hu n a x) 0 l := by
  intro n s hs a x
  rw [Nat.zero_add]
  obtain ⟨hn,e⟩ := instruction l hs
  let C := compile l q U hm hu
  have ht : 7+n+1 ≤ C.last := by rw [compile_last]; omega
  have repl : C.replace (7+n+1) a = decide (a = s.role) := by
    rw [show 7+n+1 = 8+n by omega, compile_replace, e]
  change C.tape.height (C.current (7+n+1) a x) =
    if a = s.role then s.height U x else C.tape.height (C.current (7+n) a x)
  split
  · rename_i h
    have hr : C.replace (7+n+1) a = true := by rw [repl]; exact decide_eq_true h
    change C.height (C.step (C.current (7+n+1) a x)) (C.role _) (C.rank _) = _
    rw [C.current_eq _ ht _ _ hr, C.role_current, C.rank_current,
      show 7+n+1 = 8+n by omega, compile_height, e]
  · rename_i h
    rw [C.current_stay (7+n) a x (by simp [repl,h])]

/-- Every reading obtained from regular rooms satisfies the instruction
semantics, with its actual active ranks as witnesses. -/
theorem history {Room : Type} (r : (compile l q U hm hu).Reading U Room) :
    ∃ h : History m Room, h.Run q U l := by
  let h : History m Room := ⟨fun n => r.x (7+n), level l q U hm hu⟩
  refine ⟨h, level_zero l q U hm hu, ?_, ?_⟩
  · intro n s hs
    have lv := level_along l q U hm hu n s hs
    rw [Nat.zero_add] at lv ⊢
    obtain ⟨hn,e⟩ := instruction l hs
    have ht : 7+n+1 ≤ (compile l q U hm hu).last := by rw [compile_last]; omega
    have repl (a : Fin 4) :
        (compile l q U hm hu).replace (7+n+1) a = decide (a = s.role) := by
      rw [show 7+n+1 = 8+n by omega, compile_replace, e]
    refine ⟨lv, ?_, ?_, ?_⟩
    · intro a ha
      exact r.stay (7+n) (by omega) ht a (by simp [repl,ha])
    · intro p
      have step := r.order (7+n) (by omega) ht s.role (by simp [repl]) p
      have delay (x : Fin m) : (compile l q U hm hu).delay (7+n+1) s.role x = s.delay q x := by
        rw [show 7+n+1 = 8+n by omega, compile_delay, e]
      rw [delay, delay] at step
      exact step
    · exact r.load (7+n+1) (by omega) ht
  · intro n hn a
    exact r.inj (7+n) (by omega) (by rw [compile_last]; omega) a

end DSA.Hardness.Tests
