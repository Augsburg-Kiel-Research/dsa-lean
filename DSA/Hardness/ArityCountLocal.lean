/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTime

@[expose] public section

/-!
# Local counts for long divisions

The width and the unused space are expressed in actual addresses.
Multiplicities of the different types of jobs are natural numbers.
-/

namespace DSA.Hardness.Arity

variable {a r H W Z A M : ℕ}

/-- An interval of width in `[N*a, N*a+a)` with less than one unit
unused contains exactly `N` units of occupied height. -/
theorem tight_mass {N w k slack : ℕ}
    (lo : N*a ≤ w) (hi : w < N*a+a)
    (used : k*a + slack = w) (tight : slack < a) : k = N := by
  rcases lt_trichotomy k N with lt | eq | gt
  · have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  · exact eq
  · have := Nat.mul_le_mul_right a (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at this
    omega

/-- At the end of the phase, all the jobs have height `21*a`. -/
theorem tight_children {w k slack : ℕ}
    (lo : 21*r*a ≤ w) (hi : w < 21*r*a+a)
    (used : k*(21*a) + slack = w) (tight : slack < a) : k = r := by
  rw [← Nat.mul_assoc] at used
  have := tight_mass lo hi used tight
  omega

/-- The terminal is the only kind of odd height at the first snapshot. -/
theorem terminal_odd (hr : r%2 = 1) (eq : 22*H + 41*Z + 42*W = 21*r) :
    Z%2 = 1 := by omega

theorem head_mod (eq : 22*H + 41 + 21*A + 42*W = 21*r) :
    H%21 = 1 := by omega

theorem merge_mod (eq : 64*M + 41 + 21*A + 42*W = 21*r) :
    M%21 = 1 := by omega

/-- The terminal and all heads leave in the last merge. The children
counted by `A` persist, so the two occupied heights include the same term. -/
theorem last_merge (pre : 22*H + 41 + 21*A = 21*r) (post : 63*M + 21*A = 21*r) :
    0 < M ∧ (M = 1 ↔ H = 1) := by omega

/-- The two equalities at an ordinary merge or at the last merge.
The alternatives need no information on the order of the jobs. -/
def MergeMass (r H M : ℕ) : Prop :=
  ∃ A W, 22*H + 41 + 21*A + 42*W = 21*r ∧
    ((∃ A' W', 64*M + 41 + 21*A' + 42*W' = 21*r) ∨
      (W = 0 ∧ 63*M + 21*A = 21*r))

theorem MergeMass.pos (e : MergeMass r H M) : 0 < H ∧ 0 < M := by
  obtain ⟨A,W,pre,post⟩ := e
  have := head_mod pre
  refine ⟨by omega, ?_⟩
  rcases post with ⟨A',W',eq⟩ | ⟨rfl,eq⟩
  · have := merge_mod eq
    omega
  · exact (last_merge (by simpa using pre) eq).1

end DSA.Hardness.Arity
