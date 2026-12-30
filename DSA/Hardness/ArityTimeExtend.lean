/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimePlace

@[expose] public section

/-!
# Extending a placement by an entire odd-arity round

For different sources use separation in the old tape. For two requests
from one source, project their overlap to the corresponding long division.
-/

namespace DSA.Hardness.Arity

variable {J : Type} (P : Prefix J) {a K r : ℕ}

def home (r a : ℕ) (y : J → ℕ) : Next P r → ℕ
  | .inl j => y j
  | .inr (j,k) => y j.val + offset k * a

/-- An old request is its own source. A new one uses the address band of
the terminal request that supplied it. -/
def source (r : ℕ) : Next P r → J
  | .inl j => j
  | .inr (j,_) => j.val

theorem home_bounds (hr : 7 ≤ r ∧ r%2=1) (ha : 0 < a) (hu : P.Uniform (21*r*a)) (y : J → ℕ) (i : Next P r) :
    y (source P r i) ≤ home P r a y i ∧
    home P r a y i + (extend P r ha).height i ≤ y (source P r i) + P.height (source P r i) := by
  rcases i with j | ⟨j,k⟩
  · exact ⟨le_rfl, le_rfl⟩
  · change y j.val ≤ y j.val + offset k * a ∧
      y j.val + offset k * a + units k * a ≤ y j.val + P.height j.val
    have le := top hr k
    rw [hu j, Nat.add_assoc, ← Nat.add_mul]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right a le) _⟩

private theorem project_time (ha : 0 < a) {i j : Next P r}
    (ht : (extend P r ha).start i < (extend P r ha).stop j) :
    P.start (source P r i) < P.stop (source P r j) := by
  have bound : P.start (source P r i) ≤ P.T :=
    Nat.le_of_lt_succ ((P.valid _).trans_le (P.endBy _))
  have before : P.start (source P r i) ≤ (extend P r ha).start i := by
    rcases i with i | ⟨i,k⟩
    · exact le_rfl
    · exact (bound.trans (phase P r (P.red i.val)).1).trans (Nat.le_add_right _ _)
  rcases j with j | ⟨j,k⟩
  · change (extend P r ha).start i < oldStop P r j at ht
    change P.start (source P r i) < P.stop j
    unfold oldStop at ht
    split at ht <;> omega
  · change P.start (source P r i) < P.stop j.val
    rw [j.property]
    exact Nat.lt_succ_of_le bound

/-- Compare lifetimes inside the division. A child kept to the very end
can overlap a later phase, but every arrival of its own phase precedes
its local departure. -/
private theorem before_local_end (j : P.Last) {k l : Piece r}
    (ht : base P r (P.red j.val) + arrival k < newStop P r j l) : arrival k < leaving l := by
  have := times k
  unfold newStop survives at ht
  split at ht
  · rename_i h
    have : leaving l = span r + 1 := of_decide_eq_true h
    omega
  · omega

private theorem same_source (ha : 0 < a) (y : J → ℕ) {i j : Next P r}
    (hne : i ≠ j) (eq : source P r i = source P r j)
    (hij : (extend P r ha).start i < (extend P r ha).stop j)
    (hji : (extend P r ha).start j < (extend P r ha).stop i) :
    home P r a y i + (extend P r ha).height i ≤ home P r a y j ∨
    home P r a y j + (extend P r ha).height j ≤ home P r a y i := by
  have after (x : P.Last) (k : Piece r) : oldStop P r x.val ≤ base P r (P.red x.val) + arrival k := by
    rw [oldStop, ite_eq_left x.property]
    have := times k
    omega
  rcases i with i | ⟨i,k⟩ <;> rcases j with j | ⟨j,l⟩
  · exact (hne (congrArg Sum.inl eq)).elim
  · change i = j.val at eq
    subst i
    exact (not_lt_of_ge (after j l) hji).elim
  · change i.val = j at eq
    subst j
    exact (not_lt_of_ge (after i k) hij).elim
  · have e : i = j := Subtype.ext eq
    subst j
    have diff : k ≠ l := fun e => hne (by rw [e])
    have ord := separate k l diff (before_local_end P i hij)
      (before_local_end P i hji)
    change y i.val + offset k * a + units k * a ≤ y i.val + offset l * a ∨
      y i.val + offset l * a + units l * a ≤ y i.val + offset k * a
    rcases ord with le | le <;>
      have h := Nat.mul_le_mul_right a le <;> rw [Nat.add_mul] at h <;> omega

/-- Extending any integral placement preserves its height bound. -/
theorem extend_fits (hr : 7 ≤ r ∧ r%2=1) (ha : 0 < a) (hu : P.Uniform (21*r*a)) {y : J → ℕ}
    (hy : P.input.Fits (fun j => (y j : ℝ)) (K : ℝ)) :
    (extend P r ha).input.Fits (fun j => (home P r a y j : ℝ)) (K : ℝ) := by
  refine ⟨hy.nonneg, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    have top := hy.top (source P r i)
    rw [P.integral _, Rat.cast_natCast] at top
    rw [(extend P r ha).integral _, Rat.cast_natCast]
    exact_mod_cast (home_bounds P hr ha hu y i).2.trans (by exact_mod_cast top)
  · intro i j hne hm
    have times : (extend P r ha).start i < (extend P r ha).stop j ∧
        (extend P r ha).start j < (extend P r ha).stop i := by
      simpa only [Instance.Meet, Prefix.input, Nat.cast_lt] using hm
    rw [(extend P r ha).integral _, (extend P r ha).integral _, Rat.cast_natCast, Rat.cast_natCast]
    by_cases e : source P r i = source P r j
    · exact_mod_cast same_source P ha y hne e times.1 times.2
    have meet : P.input.Meet (source P r i) (source P r j) := by
      simp only [Instance.Meet, Prefix.input, Nat.cast_lt]
      exact ⟨project_time P ha times.1, project_time P ha times.2⟩
    have apart := hy.sep _ _ e meet
    rw [P.integral _, P.integral _, Rat.cast_natCast, Rat.cast_natCast] at apart
    have nested (s t : Next P r)
        (lt : (y (source P r s) : ℝ) + P.height (source P r s) ≤ y (source P r t)) :
        (home P r a y s : ℝ) + (extend P r ha).height s ≤ home P r a y t := by
      have sep : y (source P r s) + P.height (source P r s) ≤ y (source P r t) := by exact_mod_cast lt
      exact_mod_cast (home_bounds P hr ha hu y s).2.trans (sep.trans (home_bounds P hr ha hu y t).1)
    exact apart.imp (nested i j) (nested j i)

end DSA.Hardness.Arity
