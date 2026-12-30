/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridScale

@[expose] public section

/-!
## Loss from the array and the division rounds

A failed parent accounts for at most (3^d+1)/2 red terminals. The
constant part of the resulting loss will be absorbed by replicating
the input formula. Here we retain it explicitly.
-/

namespace DSA.Hardness.Grid.Scale

variable {m d L R D : ℕ} (s : Scale m d L)
include s

private theorem factor :
    (48*d+5)*((3^d+1)/2) ≤ d*(42*3^d) := by
  have pos := s.pos
  have pow : 3 ≤ 3^d := Nat.pow_le_pow_right (by decide : 0 < 3) pos
  calc
    _ ≤ 53*d*((3^d+1)/2) := Nat.mul_le_mul_right _ (by omega)
    _ = d*(53*((3^d+1)/2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem wall (D : ℕ) (k : ℕ) :
    k*((48*d+5)*(D/(k*(42*3^d)))*((3^d+1)/2)) ≤ d*D := by
  let a := k*(42*3^d)
  calc
    _ = (48*d+5)*((3^d+1)/2)*(k*(D/a)) := by unfold a; ring
    _ ≤ d*(42*3^d)*(k*(D/a)) := Nat.mul_le_mul_right _ s.factor
    _ = d*(D/a*a) := by unfold a; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem small_loss (bound : m ≤ R + ((48*d+5)*(D/(42*3^d))+50)*((3^d+1)/2)
    + D + (d*(120*D))/12) :
    m-R+8*L*D ≤ 16*L*D+25*(3^d+1) := by
  have loss := s.wall D 1
  simp only [one_mul] at loss
  have le : 11*d+1 ≤ 8*L := by have := s.levels; have := s.low; omega
  have h := Nat.mul_le_mul_right D le
  rw [Nat.add_mul,one_mul] at h
  rw [Nat.add_mul (_*(_/_)) 50,Nat.mul_left_comm d 120] at bound
  simp only [Nat.mul_assoc] at h ⊢
  have := twice d
  omega

theorem large_loss (bound : m ≤ R + ((48*d+5)*(D/(420*L*3^d))+50)*((3^d+1)/2)
    + D + (d*(120*D))/(120*L)) :
    3*(m-R)+5*D ≤ 11*D+75*(3^d+1) := by
  have pos := s.bits_pos
  have loss := s.wall D (10*L)
  rw [show 10*L*(42*3^d) = 420*L*3^d by ring] at loss
  let A := (48*d+5)*(D/(420*L*3^d))*((3^d+1)/2)
  let B := d*(120*D)/(120*L)
  have both : A+B ≤ D := by
    have le : 3*(d*D) ≤ 2*(L*D) := by
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ s.levels
    have hb : (L*B)*120 ≤ 120*(d*D) := by
      rw [Nat.mul_comm,Nat.mul_left_comm 120 d,← Nat.mul_assoc, Nat.mul_comm _ B]
      exact Nat.div_mul_le_self (d*(120*D)) _
    have ha : 10*(L*A) ≤ d*D := by rw [← Nat.mul_assoc]; exact loss
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    omega
  rw [Nat.add_mul (_*(_/_)) 50] at bound
  change m ≤ R + (A+50*((3^d+1)/2)) + D + B at bound
  have := twice d
  omega

end DSA.Hardness.Grid.Scale
