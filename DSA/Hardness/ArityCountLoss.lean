/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountScale
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Iterating the loss bound for a fixed number of rounds

At each induction step the earlier rounds have final unit `r*b`
and the last round has unit `b`. This cancels one factor of the
arity in every contribution of the unused space.
-/

namespace DSA.Hardness.Arity

variable {m t r L b D X Y Z : ℕ}

/-- The bound on the final potential `Y` from the initial potential `X`,
multiplied by the final unit `b = B/21`. -/
def Cost (r t b D X Y : ℕ) : Prop :=
  Y*b ≤ (240*r)^t*X*b + t*240^t*r*D

theorem Cost.zero (r b D X : ℕ) : Cost r 0 b D X X := by simp [Cost]

theorem Cost.succ (old : Cost r t (r*b) D X Y)
    (step : Z*b ≤ 240*r*(Y*b + D)) : Cost r (t+1) b D X Z := by
  unfold Cost
  have large := Nat.le_mul_of_pos_right (240*r*D) (Nat.pow_pos (by decide : 0 < 240) (n := t))
  calc
    _ ≤ 240*r*(Y*b + D) := step
    _ = 240*(Y*(r*b)) + 240*r*D := by ring
    _ ≤ 240*((240*r)^t*X*(r*b) + t*240^t*r*D) + 240*r*D*240^t :=
      Nat.add_le_add (Nat.mul_le_mul_left _ old) large
    _ = _ := by rw [pow_succ,pow_succ]; ring

/-- Step six of the loss calculation, in the chronological indexing of
the rounds. The conclusion also covers the empty sequence of rounds. -/
theorem sum_losses (Φ : ℕ → ℕ)
    (step : ∀ i, i < t → let a := b*r^(t-i-1); Φ (i+1)*a ≤ 240*r*(Φ i*a + D)) :
    Cost r t b D (Φ 0) (Φ t) := by
  induction t generalizing b with
  | zero => exact Cost.zero _ _ _ _
  | succ t ih =>
    refine Cost.succ (ih (b := r*b) ?_) ?_
    · intro i hi
      have h := step i (by omega)
      have eq : b*r^(t+1-i-1) = r*b*r^(t-i-1) := by
        rw [show t+1-i-1 = t-i-1+1 by omega,pow_succ]
        ring
      dsimp only at h ⊢
      rwa [eq] at h
    · simpa using step t (Nat.lt_succ_self _)

def coefficient (t : ℕ) := 240^t*(106+21*t)
def denominator (t : ℕ) := 64*840*(t+4) + 24*coefficient t

namespace Scale

variable (s : Scale m r t L)
include s

theorem power : r^(t+2) ≤ m ∧ m ≤ 2*r^(t+2) := by
  rw [s.rows,pow_add,Nat.mul_comm (r^t),Nat.mul_add,Nat.mul_one]
  have := Nat.le_mul_of_pos_right (r^2) (Nat.pow_pos s.pos (n := t))
  omega

theorem bits_le : L ≤ (t+4)*r := by
  rw [s.bits]
  apply Nat.clog_le_of_le_pow
  calc
    _ ≤ 2*r^(t+2) := s.power.2
    _ ≤ 2^1*(2^r)^(t+2) :=
      Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = 2^(1+r*(t+2)) := by rw [← pow_mul,pow_add]
    _ ≤ 2^((t+4)*r) := Nat.pow_le_pow_right (by decide) (by
      have := s.pos
      rw [Nat.mul_comm r, Nat.add_mul,Nat.add_mul]
      omega)

theorem peak_bounds : 1680*m*L ≤ 4*(2*r^2)*(420*L*r^t) ∧
    4*(2*r^2)*(420*L*r^t) ≤ 3360*m*L := by
  rw [show 4*(2*r^2)*(420*L*r^t) = 3360*r^(t+2)*L by rw [pow_add]; ring]
  exact ⟨Nat.mul_le_mul_right _ (by have := s.power.2; omega),
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.power.1)⟩

/-- Cancelling the scale of the array wall eliminates `r^t` from the
term proportional to the unused space. -/
theorem wall_loss
    (start : X ≤ (48*r+5)*(D/(420*L*r^t))+50)
    (loss : Cost r t (40*L) D X Y) :
    Y*(840*L) ≤ coefficient t*r*D + 50*240^t*r^t*(840*L) := by
  let w := 420*L*r^t
  have hs : X*w ≤ (48*r+5)*D + 50*w := by
    refine (Nat.mul_le_mul_right w start).trans ?_
    rw [Nat.add_mul, Nat.mul_assoc (48*r+5)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_mul_le_self D w)) _
  have small : 2*(48*r+5) ≤ 106*r := by have := s.pos; omega
  calc
    _ = Y*(40*L)*21 := by ring
    _ ≤ ((240*r)^t*X*(40*L) + t*240^t*r*D)*21 := Nat.mul_le_mul_right _ loss
    _ = 240^t*2*(X*w) + 21*t*240^t*r*D := by unfold w; rw [mul_pow]; ring
    _ ≤ 240^t*2*((48*r+5)*D + 50*w) + 21*t*240^t*r*D :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _
    _ = 240^t*(2*(48*r+5))*D + 21*t*240^t*r*D + 50*240^t*r^t*(840*L) := by
      unfold w
      ring
    _ ≤ 240^t*(106*r)*D + 21*t*240^t*r*D + 50*240^t*r^t*(840*L) :=
      Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ small)) _) _
    _ = _ := by unfold coefficient; ring

/-- Cost of the matching readout, including the additive loss of
the array. The latter is absorbed using the minimum formula size. -/
theorem matching_loss {R q k : ℕ}
    (start : X ≤ (48*r+5)*(D/(420*L*r^t))+50)
    (loss : Cost r t (40*L) D X Y) (rooms : R ≤ D+Y) (read : q ≤ k+3*R+5*D) :
    (q-k)*(840*L) ≤ (8*(840*L)+3*coefficient t*r)*D + 150*240^t*r^t*(840*L) := by
  calc
    _ ≤ (8*D+3*Y)*(840*L) := Nat.mul_le_mul_right _ (by omega)
    _ = 8*D*(840*L)+3*(Y*(840*L)) := by ring
    _ ≤ 8*D*(840*L)+3*(coefficient t*r*D + 50*240^t*r^t*(840*L)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (s.wall_loss start loss)) _
    _ = _ := by ring

end Scale
end DSA.Hardness.Arity
