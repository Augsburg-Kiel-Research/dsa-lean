/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Prefix

@[expose] public section

/-!
# Placing both phases of an extension

Each new request is put into its own terminal parent's address interval.
Temporal overlap projects to overlap of the original requests. Requests
from different parents therefore need no further checks. Within one parent
the same offsets work as in the first division of the timed head prefix.
-/

namespace DSA.Hardness.Prefix

open Spacing.Division (Kind offset size)
open Spacing.Division.Kind

variable {J : Type} (P : Prefix J) {a K : ℕ}

def home (a : ℕ) (y : J → ℕ) : P.Next → ℕ
  | .inl j => y j
  | .inr (j,k) => y j.val + offset k.val * a

/-- An old request is its own source. A new one uses the address band of
the terminal request that supplied it. -/
def source : P.Next → J
  | .inl j => j
  | .inr (j,_) => j.val

theorem home_bounds (ha : 0 < a) (hu : P.Uniform (21*a)) (y : J → ℕ) (i : P.Next) :
    y (P.source i) ≤ P.home a y i ∧
    P.home a y i + (P.extend ha).height i ≤ y (P.source i) + P.height (P.source i) := by
  rcases i with j | ⟨j,k⟩
  · exact ⟨le_rfl, le_rfl⟩
  · change y j.val ≤ y j.val + offset k.val * a ∧
      y j.val + offset k.val * a + size k.val * a ≤ y j.val + P.height j.val
    have le : offset k.val + size k.val ≤ 21 := by cases k.val <;> decide
    rw [hu j, Nat.add_assoc, ← Nat.add_mul]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.mul_le_mul_right a le) _⟩

private theorem project_time (ha : 0 < a) {i j : P.Next}
    (ht : (P.extend ha).start i < (P.extend ha).stop j) :
    P.start (P.source i) < P.stop (P.source j) := by
  have bound : P.start (P.source i) ≤ P.T :=
    Nat.le_of_lt_succ ((P.valid _).trans_le (P.endBy _))
  have before : P.start (P.source i) ≤ (P.extend ha).start i := by
    rcases i with i | ⟨i,k⟩
    · exact le_rfl
    · exact (bound.trans (P.phase i.val).1).trans (Nat.le_add_right _ _)
  rcases j with j | ⟨j,k⟩
  · change (P.extend ha).start i < P.nextStop j at ht
    change P.start (P.source i) < P.stop j
    unfold nextStop at ht
    split at ht <;> omega
  · change P.start (P.source i) < P.stop j.val
    rw [j.property]
    exact Nat.lt_succ_of_le bound

/-- Compare lifetimes inside the division. A child kept to the very end
can overlap a later phase, but every arrival of its own phase precedes
its local departure. -/
private theorem before_local_end (j : J) {k l : Piece}
    (ht : P.base j + arrival k < P.pieceStop j l) : arrival k < leaving l := by
  have := piece_times k
  unfold pieceStop persistent at ht
  split at ht
  · rename_i h
    have : leaving l = 5 := of_decide_eq_true h
    omega
  · omega

private theorem one_round (k : Piece) :
    Head.Timed.start (Head.Timed.job (0 : Fin 1) k.val) = arrival k + 1 ∧
    Head.Timed.stop (Head.Timed.job (0 : Fin 1) k.val) = leaving k + 1 := by
  rcases k with ⟨k,hk⟩
  cases k <;> first | contradiction | exact ⟨rfl,rfl⟩

private theorem within_parent (k l : Piece) (hne : k ≠ l)
    (hkl : arrival k < leaving l) (hlk : arrival l < leaving k) :
    offset k.val + size k.val ≤ offset l.val ∨ offset l.val + size l.val ≤ offset k.val := by
  let f (z : Piece) := Head.Timed.job (0 : Fin 1) z.val
  have ne : f k ≠ f l := by
    intro e
    apply hne
    exact Subtype.ext (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj e))).2
  have overlap (x y : Piece) (ht : arrival x < leaving y) :
      Head.Timed.start (f x) < Head.Timed.stop (f y) := by
    unfold f
    rw [(one_round x).1, (one_round y).2]
    omega
  simpa [f, Head.Timed.job, Head.Timed.home, Head.Timed.units] using
    Head.Timed.home_separate _ _ ne (overlap k l hkl) (overlap l k hlk)

private theorem same_source (ha : 0 < a) (y : J → ℕ) {i j : P.Next}
    (hne : i ≠ j) (eq : P.source i = P.source j)
    (hij : (P.extend ha).start i < (P.extend ha).stop j)
    (hji : (P.extend ha).start j < (P.extend ha).stop i) :
    P.home a y i + (P.extend ha).height i ≤ P.home a y j ∨
    P.home a y j + (P.extend ha).height j ≤ P.home a y i := by
  have after (x : P.Last) (k : Piece) : P.nextStop x.val ≤ P.base x.val + arrival k := by
    rw [nextStop, ite_eq_left x.property]
    have := piece_times k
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
    have ord := within_parent k l diff (P.before_local_end i.val hij)
      (P.before_local_end i.val hji)
    change y i.val + offset k.val * a + size k.val * a ≤ y i.val + offset l.val * a ∨
      y i.val + offset l.val * a + size l.val * a ≤ y i.val + offset k.val * a
    rcases ord with le | le <;>
      have h := Nat.mul_le_mul_right a le <;> rw [Nat.add_mul] at h <;> omega

/-- Extending any integral placement preserves its height bound. -/
theorem extend_fits (ha : 0 < a) (hu : P.Uniform (21*a)) {y : J → ℕ}
    (hy : P.input.Fits (fun j => (y j : ℝ)) (K : ℝ)) :
    (P.extend ha).input.Fits (fun j => (P.home a y j : ℝ)) (K : ℝ) := by
  refine ⟨hy.nonneg, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    have top := hy.top (P.source i)
    rw [P.integral _, Rat.cast_natCast] at top
    rw [(P.extend ha).integral _, Rat.cast_natCast]
    exact_mod_cast (P.home_bounds ha hu y i).2.trans (by exact_mod_cast top)
  · intro i j hne hm
    have times : (P.extend ha).start i < (P.extend ha).stop j ∧
        (P.extend ha).start j < (P.extend ha).stop i := by
      simpa only [Instance.Meet, input, Nat.cast_lt] using hm
    rw [(P.extend ha).integral _, (P.extend ha).integral _, Rat.cast_natCast, Rat.cast_natCast]
    by_cases e : P.source i = P.source j
    · exact_mod_cast P.same_source ha y hne e times.1 times.2
    have meet : P.input.Meet (P.source i) (P.source j) := by
      simp only [Instance.Meet, input, Nat.cast_lt]
      exact ⟨P.project_time ha times.1, P.project_time ha times.2⟩
    have apart := hy.sep _ _ e meet
    rw [P.integral _, P.integral _, Rat.cast_natCast, Rat.cast_natCast] at apart
    have nested (s t : P.Next)
        (lt : (y (P.source s) : ℝ) + P.height (P.source s) ≤ y (P.source t)) :
        (P.home a y s : ℝ) + (P.extend ha).height s ≤ P.home a y t := by
      have sep : y (P.source s) + P.height (P.source s) ≤ y (P.source t) := by exact_mod_cast lt
      exact_mod_cast (P.home_bounds ha hu y s).2.trans (sep.trans (P.home_bounds ha hu y t).1)
    exact apart.imp (nested i j) (nested j i)

end DSA.Hardness.Prefix
