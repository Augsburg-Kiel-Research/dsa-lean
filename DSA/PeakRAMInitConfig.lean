/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitBounds
public import DSA.PeakRAMNominalSolve
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

open Machine.SweepTape

variable {n d B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m : Mem}

def factor (X : Instance (Fin n)) (d : ℕ) := scale (Restore.multiplier X d) (q d)

omit [Nonempty (Fin n)] in
theorem factor_le (X : Instance (Fin n)) (hd : 0 < d) :
    factor X d ≤ scale (64*n^2*d) (q d) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Restore.multiplier_bound X hd))

set_option exponentiation.threshold 10000 in
omit [Nonempty (Fin n)] in
theorem polynomial (X : Instance (Fin n)) (hd : 0 < d) (hb : (budget n d)^10000 ≤ B) :
    (basePtr n (rows d) + factor X d + n + q d + horizon n + 2)^10000 ≤ B :=
  (Nat.pow_le_pow_left ((space (n := n) hd le_rfl).cells _ (factor_le X hd)).2.2 _).trans hb

omit [Nonempty (Fin n)] in
theorem row_bound (hd : 0 < d) (r : ℕ) (h : (r:ℚ)*Restore.tolerance d^18 ≤ 2) :
    r ≤ rows d := by
  change (r:ℚ)*(1/(q d:ℚ))^18 ≤ 2 at h
  have := positive hd
  rw [div_pow,one_pow,mul_one_div,div_le_iff₀ (by positivity)] at h
  exact_mod_cast h

omit [Nonempty (Fin n)] in
theorem on_grid (n x : ℕ) : Grid (unit n) (depthBound (2*n)) x := by
  refine ⟨x,?_⟩
  simp [Code,unit]

def config (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) :
    Grouping.Config ↥(Restore.selected X d) B where
  X := Restore.restricted X d
  tag := subtag (Restore.selected X d)
  τ := Restore.tolerance d
  N := n
  R := rows d
  s := factor X d
  w := unit n
  H := horizon n
  maxDepth := depthBound (2*n)
  small := Restore.assumptions X hd
  tags i := i.val.isLt
  scale := scale_pos (Restore.multiplier_pos X d) (positive hd)
  unit := unit_pos n
  rows := row_bound hd
  cap := (h.cells _ (factor_le X hd)).1
  count := by have := h.jobs;omega
  sums := (h.cells _ (factor_le X hd)).2.1
  startGrid i := on_grid n (Near.left X i.val)
  stopGrid i := on_grid n (Near.right X i.val)

def rootCall (X : Instance (Fin n)) (d : ℕ) :=
  root (Machine.SweepTape.ordered (Restore.selected X d)) (2*n)

structure Post (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) (m : Mem) : Prop where
  input : InputFields (config X hd h) m
  loaded : Loaded (config X hd h) (rootCall X d) m
  persistent : Nominal.Persistent X d (unit n) m
  first : m 54 = 0
  second : m 55 = 0
  third : m 56 = 0
  pointer : m 57 = afterTmp n (rows d)
  free : m 58 = afterTmp n (rows d)
  outside : ∀ j, B ≤ j → m j = 0

end DSA.RAM.Peak.Init
