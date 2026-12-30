/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Blue
public import DSA.Hardness.Loss

@[expose] public section

/-!
# Parameters of the separating prefix

At level z the head construction produces 3^z alternating blocks.
The remaining rounds end at level ℓ. A terminal block has height
7 times the final unit, exactly the space used by four test roles.
-/

namespace DSA.Hardness.Prefix

structure Scale (m ℓ L z K : ℕ) : Prop where
  size : 2 ≤ m
  ternary : 2*m-1 = 3^ℓ
  bits : L = Nat.clog 2 m
  start : z = max 1 (Nat.clog 3 L)
  peak : K = (2*m-1)*(840*L)

namespace Scale

variable {m ℓ L z K : ℕ} (p : Scale m ℓ L z K)

include p

theorem pos : 0 < L := (peak_bounds p.size p.bits p.peak).1

theorem levels : z ≤ ℓ ∧ ℓ ≤ L ∧ 3^z ≤ 3*L :=
  level_bounds p.size p.ternary p.bits p.start

private theorem first_width : 3 ≤ 3^z := by
  have hz : 1 ≤ z := p.start ▸ le_max_left 1 (Nat.clog 3 L)
  simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) hz

theorem heads : 2*((3^z-1)/2)+1 = 3^z := by
  have odd (n : ℕ) : 3^n % 2 = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ]; omega
  have := p.first_width
  have := odd z
  omega

theorem nonzero : 0 < (3^z-1)/2 := by
  have := p.first_width
  omega

theorem width : 2*m-1 = length ((3^z-1)/2) (ℓ-z) := by
  rw [length, p.heads, ← pow_add, Nat.add_sub_of_le p.levels.1, p.ternary]

theorem cap : K = capacity ((3^z-1)/2) (ℓ-z) (120*L) := by
  rw [capacity, ← p.width, p.peak]
  ring

theorem rounds : ℓ-z ≤ L := (Nat.sub_le ℓ z).trans p.levels.2.1

theorem small {D : ℕ} (h : 7 * 3^z * D < K) : D < 120*L*3^(ℓ-z) := by
  apply Nat.lt_of_mul_lt_mul_left (a := 7 * 3^z)
  rw [p.cap, capacity, length, p.heads] at h
  exact h.trans_eq (by ring)

/-- The timed prefix and its explicit placement. -/
def front : Built :=
  build ((3^z-1)/2) (ℓ-z) (120*L) (Nat.mul_pos (by decide) p.pos)

theorem spec : Spec ((3^z-1)/2) (ℓ-z) (120*L) p.front :=
  specification _ _ _

theorem uniform : p.front.P.Uniform (4*(210*L)) := by
  rw [show 4*(210*L) = 7*(120*L) by omega]
  exact p.spec.uniform

/-- In the explicit placement the even positions are red. -/
theorem addresses :
    ∃ e : p.front.P.Last ≃ Fin (2*m-1), ∀ j,
      p.front.y j.val = (e j).val * (7*(120*L)) ∧
      (p.front.P.red j.val = true ↔ (e j).val%2 = 0) := by
  have fit := p.spec.fits
  rw [capacity, ← p.width] at fit
  exact p.front.P.addresses (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) p.pos))
    p.spec.uniform (p.spec.terminals.trans p.width.symm) p.spec.grid fit

/-- Counting by identities transfers the number of blue walls to
every integral packing, regardless of the order of its survivors. -/
theorem blue_count {y : p.front.J → ℕ} {H : ℕ} (hp : p.front.P.Packed y H) :
    (p.front.P.side y false).card = m-1 := by
  obtain ⟨e, he⟩ := p.addresses
  exact p.front.P.blue_count hp e (fun j => (he j).2)

end Scale
end DSA.Hardness.Prefix
