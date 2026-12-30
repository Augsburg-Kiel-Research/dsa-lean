/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Along
public import DSA.Hardness.CompileCounts

@[expose] public section

/-!
# Rank order over sequences of tests

Each ordinary replacement preserves the order of its event offsets.
The triple roles obey that order throughout the program. The coordinate
roles obey it in each phase and preserve the corresponding order of
classes at the two transitions.
-/

namespace DSA.Hardness.Tests.History
open Ranks

variable {m q U n : ℕ} {Room : Type} {h : History m Room} {l : Code m}

def Ordered (q : ℕ) (a : Fin 4) (l : Code m) : Prop :=
  ∀ s ∈ l, s.role = a → ∀ x, s.delay q x = ordinary a x

/-- Only instructions changing the given role can affect its rank. -/
theorem moves (run : Along (h.Step q U) n l) {a : Fin 4} (ho : Ordered q a l)
    (r : Room) {i j : ℕ} (hi : n ≤ i) (hij : i ≤ j) (hj : j ≤ n+l.length) :
    ordinary a (h.x i a r) ≤ ordinary a (h.x j a r) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    refine (ih (by omega)).trans ?_
    have hk : j-n < l.length := by omega
    let s := l[j-n]
    have step : h.Step q U j s := by
      have hh := run (j-n) s (List.getElem?_eq_getElem hk)
      rwa [Nat.add_sub_of_le (by omega : n ≤ j)] at hh
    by_cases he : s.role = a
    · have eq := ho s (List.getElem_mem hk) he
      have le := step.order r
      rw [eq, eq, he] at le
      exact le
    · rw [step.stay a (Ne.symm he)]

private theorem ordered_append {a : Fin 4} {u v : Code m}
    (hu : Ordered q a u) (hv : Ordered q a v) : Ordered q a (u ++ v) := by
  intro s hs
  exact (List.mem_append.mp hs).elim (hu s) (hv s)

private theorem ordered_loop {a : Fin 4} (L : ℕ) (f : ℕ → Code m)
    (hf : ∀ i, Ordered q a (f i)) : Ordered q a ((List.range L).flatMap f) := by
  intro s hs
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hs
  exact hf i s hi

private theorem test_order (q : ℕ) (a b c : Fin 4) (f g : Bit m) :
    Ordered q a (test b c f g) := by
  intro s hs e x
  subst a
  simp only [test, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rfl

theorem enter_order (q m L : ℕ) (a b c : Fin 4) :
    Ordered q a (enter m L b c) :=
  ordered_loop L _ (fun _ => test_order _ _ _ _ _ _)

theorem leave_order (q m L : ℕ) (a b c : Fin 4) :
    Ordered q a (leave m L b c) :=
  ordered_loop L _ (fun _ => test_order _ _ _ _ _ _)

theorem phase_order (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (g : Fin 3) (a : Fin 4) :
    Ordered q a (phase v W L g) := by
  refine ordered_append (ordered_append (enter_order _ _ _ _ _ _) ?_)
    (leave_order _ _ _ _ _ _)
  exact ordered_loop L _ (fun _ =>
    ordered_append (test_order _ _ _ _ _ _) (test_order _ _ _ _ _ _))

theorem triple_order (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (a : Fin 4)
    (ha : a = 0 ∨ a = 1) : Ordered q a (program v W L) := by
  have skip : Ordered q a (sync m) := by
    intro s hs e
    simp only [sync, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases ha with rfl | rfl <;> rcases hs with rfl | rfl <;> simp at e
  unfold program
  exact ordered_append (ordered_append (ordered_append (ordered_append (ordered_append
    (ordered_append (enter_order _ _ _ _ _ _) (phase_order _ _ _ _ _)) skip)
    (phase_order _ _ _ _ _)) skip) (phase_order _ _ _ _ _)) (leave_order _ _ _ _ _ _)

/-- Within a class the coordinate rank can change arbitrarily. For each
room the positive role cannot lower its class and the negative role
cannot raise it. -/
theorem sync_class (run : Along (h.Step q U) n (sync m)) (r : Room) :
    classCode q (h.x n 2 r).val ≤ classCode q (h.x (n+2) 2 r).val ∧
    classCode q (h.x (n+2) 3 r).val ≤ classCode q (h.x n 3 r).val := by
  obtain ⟨p,st⟩ := along_cons.mp run
  obtain ⟨t,_⟩ := along_cons.mp st
  have plus := p.order r
  have minus := t.order r
  change classCode q (h.x n 2 r).val ≤ classCode q (h.x (n+1) 2 r).val at plus
  change 1 - classCode q (h.x (n+1) 3 r).val ≤ 1 - classCode q (h.x (n+2) 3 r).val at minus
  rw [p.stay 3 (by decide : (3 : Fin 4) ≠ 2)] at minus
  have bound (z : ℕ) : classCode q z ≤ 1 := by unfold classCode; split <;> omega
  have := bound (h.x n 3 r).val
  have := bound (h.x (n+2) 3 r).val
  exact ⟨by rw [show n+2 = n+1+1 from rfl, t.stay 2 (by decide : (2 : Fin 4) ≠ 3)]; exact plus, by omega⟩

end DSA.Hardness.Tests.History
