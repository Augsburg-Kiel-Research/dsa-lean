/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Measurements
public import DSA.Hardness.TestSeatProgram

@[expose] public section

/-!
## Realizing the program by fixed addresses

Join the initialization table to an instruction path at checkpoint
seven. The measured heights follow the same recurrence as the path.
The resulting seating also works between checkpoints, so every
request receives a single offset and room for its whole lifetime.
-/

namespace DSA.Hardness.Tests

variable {m q U : ℕ}

namespace Frame

def start (U : ℕ) (ρ : Map m) (n : ℕ) : Frame m where
  home := ρ
  offset a _ := StartTable.offset U n a
  height a _ := StartTable.height U n a

def whole (U : ℕ) (ρ : Map m) (f : ℕ → Frame m) (n : ℕ) : Frame m :=
  if n < 7 then start U ρ n else f (n-7)

theorem whole_start {f : ℕ → Frame m} {ρ : Map m}
    (h₀ : f 0 = normal U ρ) (n : ℕ) (hn : n < 8) :
    whole U ρ f n = start U ρ n := by
  by_cases h : n < 7
  · simp [whole, h]
  · have hn' : n = 7 := by omega
    subst n
    change f 0 = start U ρ 7
    rw [h₀]
    unfold normal start
    congr 1
    · funext a _
      exact (StartTable.normal U le_rfl a).2.symm
    · funext a _
      exact (StartTable.normal U le_rfl a).1.symm

theorem whole_later (U : ℕ) (ρ : Map m) (f : ℕ → Frame m) (n : ℕ) :
    whole U ρ f (7+n) = f n := by simp [whole]

/-- Retain the supplied frames as executable checkpoint addresses. -/
def seatFromMoves {l : Code m} {ρ : Map m} (hm : 0 < m) (hu : 6 ≤ U)
    (f : ℕ → Frame m) (h₀ : f 0 = normal U ρ)
    (moves : ∀ n s, l[n]? = some s → Move q U s (f n) (f (n+1))) :
    (compile l q U hm hu).Seating (4*U) := by
  let C := compile l q U hm hu
  have prep : C.Prepared U := compile_prepared l q U hm hu
  have lookup (n : ℕ) (hn : n < l.length) : l[n]? = some (action l n) :=
    List.getElem?_eq_some_iff.mpr ⟨hn, (action_eq l n hn).symm⟩
  have measured (n : ℕ) (hn : n ≤ l.length) :
      (f n).Valid U ∧ level l q U hm hu n = (f n).height := by
    induction n with
    | zero =>
      rw [h₀, level_zero]
      exact ⟨normal_valid U ρ, rfl⟩
    | succ n ih =>
      have hs := lookup n hn
      have step := moves n _ hs
      have lev := level_along l q U hm hu n _ hs
      rw [Nat.zero_add] at lev
      refine ⟨step.valid, ?_⟩
      funext a x
      rw [lev, step.change, (ih (by omega)).2]
  have at_check (n : ℕ) (hn : n ≤ C.last) :
      (whole U ρ f n).Valid U ∧
        ∀ a x, C.tape.height (C.current n a x) = (whole U ρ f n).height a x := by
    by_cases h7 : n < 7
    · rw [whole_start h₀ n (by omega)]
      exact ⟨⟨fun a _ => StartTable.inside hu n a,
        fun a b e _ _ _ => StartTable.apart hu n a b e⟩, prep.initial_height (by omega)⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h7)
      rw [whole_later]
      rw [compile_last] at hn
      have hi := measured i (by omega)
      exact ⟨hi.1, fun a x => congrFun (congrFun hi.2 a) x⟩
  refine {
    home := fun n => (whole U ρ f n).home
    offset := fun n => (whole U ρ f n).offset
    stay := ?_
    synchronous := ?_
    single := ?_
    inside := ?_
    apart := ?_ }
  · intro n hn a ha
    by_cases h7 : n < 7
    · rw [whole_start h₀ n (by omega), whole_start h₀ (n+1) (by omega)]
      rw [prep.init (n+1) (by omega)] at ha
      exact ⟨rfl, funext fun _ => (StartTable.unchanged U n a ha).2⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h7)
      rw [compile_last] at hn
      rw [show 7+i+1 = 8+i by omega, compile_replace] at ha
      rw [Nat.add_assoc, whole_later, whole_later]
      exact (moves i _ (lookup i (by omega))).stay a (by simpa using ha)
  · intro n hn a x y he
    by_cases h7 : n < 7
    · simp [compile, show n+1 < 8 by omega]
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h7)
      rw [compile_last] at hn
      rw [Nat.add_assoc, whole_later, whole_later] at he
      rw [show 7+i+1 = 8+i by omega, compile_delay, compile_delay]
      exact (moves i _ (lookup i (by omega))).synchronous a x y he
  · intro n hn
    by_cases h8 : n+1 < 8
    · exact .inl (by simp [compile, h8])
    · exact .inr (prep.single (n+1) (by omega) hn)
  · intro n hn a x
    obtain ⟨valid, ht⟩ := at_check n hn
    rw [ht]
    exact valid.inside a x
  · intro n hn a b hab x y room
    obtain ⟨valid, ht⟩ := at_check n hn
    rw [ht, ht]
    exact valid.apart a b hab x y room

/-- Any path from the ordinary blocks extends to a seating of the
compiled calendar, including all initialization requests. -/
theorem Path.seating {l : Code m} {ρ : Map m} {G : Frame m}
    (h : Path q U (normal U ρ) l G) (hm : 0 < m) (hu : 6 ≤ U) :
    Nonempty ((compile l q U hm hu).Seating (4*U)) := by
  obtain ⟨f, h₀, moves⟩ := h.frames
  exact ⟨seatFromMoves hm hu f h₀ moves⟩

end Frame

/-- Completeness of the three-height test program for one copy per triple. -/
theorem program_layout {v W : Fin 3 → Fin m → Fin q} (p : Plan v W 1)
    (L : ℕ) (hm : 0 < m) (hu : 6 ≤ U) :
    Nonempty ((compile (program v W L) q U hm hu).tape.Layout m (4*U)) := by
  obtain ⟨s⟩ := (Frame.program_path p hu L).seating hm hu
  exact ⟨s.layout⟩

end DSA.Hardness.Tests
