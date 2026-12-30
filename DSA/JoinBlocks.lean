/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPhases
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
# A multiscale subfamily for the boxing lower bound

Use m = 4^(h+1) periods. At scale d = 4^k, partition them into
blocks of 4d periods. In each block use all pairs from the first
d periods to the last d periods, with positions spaced by d in
both phases. Each block contains exactly m² unit requests. The
range of a lifetime in periods determines the scale uniquely.
-/

namespace DSA.Join.Phases.Blocks
open Finset

abbrev Scale (h : ℕ) := Fin (h+1)
def size (h : ℕ) := 4^(h+1)

variable {h : ℕ}

def d (k : Scale h) := 4^k.val
def q (k : Scale h) := 4^(h-k.val)

theorem size_pos (h) : 0 < size h := Nat.pow_pos (by decide)
theorem d_pos (k : Scale h) : 0 < d k := Nat.pow_pos (by decide)
theorem q_pos (k : Scale h) : 0 < q k := Nat.pow_pos (by decide)
theorem size_eq (k : Scale h) : d k * (4*q k) = size h := by
  rw [d,q,size,mul_comm 4,← pow_succ,← pow_add]
  congr 1
  omega

theorem block_eq (k : Scale h) : 4*d k * q k = size h := by
  rw [← size_eq k]
  ring

theorem scale_gap {k l : Scale h} (hl : k < l) : 4*d k ≤ d l := by
  rw [d,d,mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hl

abbrev Digit (k : Scale h) := Fin (d k) × Fin (4*q k)
abbrev Family (k : Scale h) := Fin (q k) × Digit k × Digit k
abbrev Job (h : ℕ) := Σ k : Scale h, Family k

def base (i : Job h) := 4*d i.1 * i.2.1.val
def first (i : Job h) := base i + i.2.2.1.1.val
def last (i : Job h) := base i + 3*d i.1 + i.2.2.2.1.val
def x (i : Job h) := d i.1 * i.2.2.1.2.val
def y (i : Job h) := d i.1 * i.2.2.2.2.val

theorem block_end (i : Job h) : base i + 4*d i.1 ≤ size h := by
  rw [base,← Nat.mul_succ,← block_eq i.1]
  exact Nat.mul_le_mul_left _ i.2.1.isLt

theorem first_bounds (i : Job h) : base i ≤ first i ∧ first i < base i + d i.1 :=
  ⟨Nat.le_add_right _ _,Nat.add_lt_add_left i.2.2.1.1.isLt _⟩

theorem last_bounds (i : Job h) :
    base i + 3*d i.1 ≤ last i ∧ last i < base i + 4*d i.1 := by
  have hh := i.2.2.2.1.isLt
  unfold last
  omega

theorem x_bound (i : Job h) : x i < size h := by
  rw [x,← size_eq i.1]
  exact Nat.mul_lt_mul_of_pos_left i.2.2.1.2.isLt (d_pos _)

theorem y_bound (i : Job h) : y i < size h := by
  rw [y,← size_eq i.1]
  exact Nat.mul_lt_mul_of_pos_left i.2.2.2.2.isLt (d_pos _)

theorem different_scale {i j : Job h} (hi : first i = first j) (hj : last i = last j) :
    ¬i.1 < j.1 := by
  intro hl
  have := scale_gap hl
  have := first_bounds i
  have := first_bounds j
  have := last_bounds i
  have := last_bounds j
  omega

theorem same_block {k : Scale h} (u v : Family k)
    (hi : first ⟨k,u⟩ = first ⟨k,v⟩) : u.1 = v.1 := by
  have lt (i j : Family k) (hl : i.1 < j.1) : first ⟨k,i⟩ < first ⟨k,j⟩ := by
    have hh := Nat.mul_le_mul_left (4*d k) (show i.1.val + 1 ≤ j.1.val from hl)
    rw [Nat.mul_succ] at hh
    have hu := i.2.1.1.isLt
    simp only [first,base]
    omega
  exact le_antisymm (le_of_not_gt (fun hl => (lt _ _ hl).ne hi.symm))
    (le_of_not_gt (fun hl => (lt _ _ hl).ne hi))

theorem close_mul {a b d : ℕ} (h : d*a < d*b + d) : a ≤ b := by
  by_contra! hn
  have hu := Nat.mul_le_mul_left d (show b+1 ≤ a from hn)
  rw [Nat.mul_succ] at hu
  omega

theorem separated {i j : Job h} (hi : first i = first j) (hj : last i = last j)
    (hx : x i < x j + d i.1) (hx' : x j < x i + d i.1)
    (hy : y i < y j + d i.1) (hy' : y j < y i + d i.1) : i = j := by
  have he := le_antisymm (le_of_not_gt (different_scale hi.symm hj.symm))
    (le_of_not_gt (different_scale hi hj))
  rcases i with ⟨k,u⟩
  rcases j with ⟨l,v⟩
  change k = l at he
  subst l
  have hb := same_block u v hi
  simp only [first,last,base,hb,Nat.add_right_inj] at hi hj
  have hf : u.2.1.2 = v.2.1.2 :=
    Fin.ext (le_antisymm (close_mul hx) (close_mul hx'))
  have hg : u.2.2.2 = v.2.2.2 :=
    Fin.ext (le_antisymm (close_mul hy) (close_mul hy'))
  have hu : u = v :=
    Prod.ext hb (Prod.ext (Prod.ext (Fin.ext hi) hf) (Prod.ext (Fin.ext hj) hg))
  rw [hu]

def table (h : ℕ) : Schedule (Job h) (size h) (2*size h) where
  enter i := 2*first i+1
  leave i := 2*last i
  x := x
  y := y
  w i := d i.1
  width := size_pos h
  ordered i := by have := first_bounds i; have := last_bounds i; omega
  bound i := by have := last_bounds i; have := block_end i; omega
  odd i := by omega
  even i := by omega
  xb := x_bound
  yb := y_bound
  wb i := by have := block_end i; omega
  distinct i j he hf := separated (by omega) (by omega)

end DSA.Join.Phases.Blocks
