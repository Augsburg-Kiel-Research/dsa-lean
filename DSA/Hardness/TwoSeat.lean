/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoCompile
public import DSA.Hardness.TwoSeatIndex
public import DSA.Hardness.TwoSeatProgram

@[expose] public section

/-!
## Fixed addresses for the complete two-height program

Join the swap table to the instruction path at checkpoint sixteen.
The heights from the compiler coincide with the path heights for
every rank copy. Synchronization gives disjointness between the
checkpoints as well.
-/

namespace DSA.Hardness.Two

variable {m q k r h : ℕ}

namespace Frame

private def whole (h : ℕ) (ρ : Routing m k) (f : ℕ → Frame m k) (n : ℕ) : Frame m k :=
  if n < 16 then initial h ρ n else f (n-16)

private theorem whole_start {f : ℕ → Frame m k} {ρ : Routing m k}
    (h₀ : f 0 = normal h ρ) (n : ℕ) (hn : n < 17) :
    whole h ρ f n = initial h ρ n := by
  by_cases lt : n < 16
  · simp [whole, lt]
  · have eq : n = 16 := by omega
    subst n
    exact h₀.trans (initial_end h ρ).symm

private theorem whole_later (h : ℕ) (ρ : Routing m k) (f : ℕ → Frame m k) (n : ℕ) :
    whole h ρ f (16+n) = f n := by simp [whole]

/-- Every numbering of all labeled copies produces a seating in the
corresponding repeated calendar. -/
theorem Path.seating {l : List (Change m)} {ρ : Routing m k} {G : Frame m k}
    (p : Path q h (normal h ρ) l G) (hm : 0 < m) (hh : 3 ≤ h)
    (e : Fin r ≃ Index m k) :
    Nonempty (((compile l q h hm hh).byRank (fun x => (e x).1)).Seating (4*h+2)) := by
  obtain ⟨f, h₀, moves⟩ := p.frames
  let C := compile l q h hm hh
  let D := C.byRank (fun x => (e x).1)
  have lookup (n : ℕ) (hn : n < l.length) : l[n]? = some (action l n) :=
    List.getElem?_eq_some_iff.mpr ⟨hn, (action_eq l n hn).symm⟩
  have measured (n : ℕ) (hn : n ≤ l.length) :
      (f n).Valid h ∧ ∀ a x, level l q h hm hh n a x.1 = (f n).height a x := by
    induction n with
    | zero =>
      rw [h₀, level_zero]
      exact ⟨initial_valid hh ρ 0, fun _ _ => rfl⟩
    | succ n ih =>
      have hs := lookup n hn
      have step := moves n _ hs
      have lev := level_along l q h hm hh n _ hs
      rw [Nat.zero_add] at lev
      refine ⟨step.valid, ?_⟩
      intro a x
      rw [lev, step.change, (ih (by omega)).2 a x]
  have at_check (n : ℕ) (hn : n ≤ D.last) :
      (whole h ρ f n).Valid h ∧
        ∀ a x, D.tape.height (D.current n a x) = (whole h ρ f n).height a (e x) := by
    have old (a x) : D.tape.height (D.current n a x) =
        C.tape.height (C.current n a (e x).1) := by
      rw [Calendar.byRank_height, Calendar.original_current]
    by_cases lt : n < 16
    · rw [whole_start h₀ n (by omega)]
      exact ⟨initial_valid hh ρ n, fun a x =>
        (old a x).trans (initial_height l q h hm hh (n:=n) (by omega) a _)⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
      rw [whole_later]
      change 16+i ≤ 16+l.length at hn
      have hi := measured i (by omega)
      exact ⟨hi.1, fun a x => (old a x).trans (hi.2 a (e x))⟩
  refine ⟨{
    home := fun n a => number e ((whole h ρ f n).home a)
    offset := fun n a x => (whole h ρ f n).offset a (e x)
    stay := ?_
    synchronous := ?_
    single := ?_
    inside := ?_
    apart := ?_ }⟩
  · intro n hn a ha
    change C.replace (n+1) a = false at ha
    change n+1 ≤ 16+l.length at hn
    by_cases lt : n < 16
    · rw [whole_start h₀ n (by omega), whole_start h₀ (n+1) (by omega)]
      have rep : SwapTable.replace (n+1) a = false := by
        simpa [C, compile, show n+1 < 17 by omega] using ha
      exact ⟨rfl, funext fun _ => (SwapTable.unchanged h n a rep).2⟩
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
      rw [show 16+i+1 = 17+i by omega, compile_replace] at ha
      rw [Nat.add_assoc, whole_later, whole_later]
      obtain ⟨eq,eq'⟩ := (moves i _ (lookup i (by omega))).stay a (by simpa using ha)
      rw [eq, eq']
      exact ⟨rfl, rfl⟩
  · intro n hn a x y he
    change n+1 ≤ 16+l.length at hn
    change C.delay (n+1) a (e x).1 = C.delay (n+1) a (e y).1
    by_cases lt : n < 16
    · simp [C, compile, show n+1 < 17 by omega]
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt lt)
      rw [Nat.add_assoc, whole_later, whole_later] at he
      rw [show 16+i+1 = 17+i by omega, compile_delay, compile_delay]
      exact (moves i _ (lookup i (by omega))).synchronous a (e x) (e y) (number_eq e he)
  · intro n _
    change C.span (n+1) = 1 ∨ ∃! a, C.replace (n+1) a = true
    by_cases lt : n+1 < 17
    · exact .inl (by simp [C, compile, lt])
    · right
      refine ⟨(action l (n+1-17)).role, ?_, ?_⟩
      · simp [C, compile, lt]
      · intro a ha
        simpa [C, compile, lt] using ha
  · intro n hn a x
    obtain ⟨valid, ht⟩ := at_check n hn
    rw [ht]
    exact valid.inside a (e x)
  · intro n hn a b hab x y room
    obtain ⟨valid, ht⟩ := at_check n hn
    rw [ht, ht]
    exact valid.apart a b hab (e x) (e y) (number_eq e room)

end Frame

variable {v W : Fin 3 → Fin m → Fin q}

theorem program_layout_copies (p : Plan v W k) (L : ℕ) (hm : 0 < m) (hh : 3 ≤ h)
    (e : Fin r ≃ Index m k) :
    Nonempty (((compile (steps (program v W L)) q h hm hh).byRank
      (fun x => (e x).1)).tape.Layout r (4*h+2)) := by
  obtain ⟨s⟩ := (Frame.program_path p hh L).seating hm hh e
  exact ⟨s.layout⟩

/-- A matching plan seats the original requests in m rooms of width 4h+2. -/
theorem program_layout (p : Plan v W 1) (L : ℕ) (hm : 0 < m) (hh : 3 ≤ h) :
    Nonempty ((compile (steps (program v W L)) q h hm hh).tape.Layout m (4*h+2)) :=
  program_layout_copies p L hm hh (oneCopy m)

end DSA.Hardness.Two
