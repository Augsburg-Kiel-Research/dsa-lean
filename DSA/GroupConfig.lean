/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRegions

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ} {f mass : ℕ → ℚ}
variable [Fintype ι] [DecidableEq ι]

/-- Global dimensions and arithmetic invariants, independent of the call. -/
structure Config (ι : Type) [Fintype ι] (B : ℕ) where
  X : Instance ι
  tag : ι ↪ ℕ
  τ : ℚ
  N : ℕ
  R : ℕ
  s : ℕ
  w : ℕ
  H : ℕ
  maxDepth : ℕ
  small : Assumptions X τ
  tags : ∀ i, tag i < N
  scale : 0 < s
  unit : 0 < w
  rows : ∀ r : ℕ, (r:ℚ)*τ^18 ≤ 2 → r ≤ R
  cap : Cohort.U N s H ≤ B
  count : N ≤ B
  sums : s*(1+N) ≤ B
  startGrid : ∀ i, Grid w maxDepth (X.start i)
  stopGrid : ∀ i, Grid w maxDepth (X.stop i)

variable {C : Config ι B}

structure InputFields (C : Config ι B) (m : Mem) : Prop where
  capacity : Code C.s (C.τ^18) (m 0)
  scale : m 8 = C.s
  horizon : m 9 = C.H
  count : m 10 = C.N
  cube : Code C.s (C.τ^3) (m 11)
  sixth : Code C.s (C.τ^6) (m 12)
  level : Code C.s C.τ (m 32)
  mark : Code C.s (3*C.τ/4) (m 33)
  rows : m 52 = C.R+1
  base : m 96 = basePtr C.N C.R
  start : ∀ i, Code C.w (C.X.start i) (m (loc 3 (C.tag i)))
  stop : ∀ i, Code C.w (C.X.stop i) (m (loc 4 (C.tag i)))
  height : ∀ i, Code C.s (C.X.height i) (m (loc 2 (C.tag i)))
  limit : ∀ i, m (loc 4 (C.tag i)) ≤ C.H

def constants (i : ℕ) := i = 0 ∨ (8 ≤ i ∧ i ≤ 12) ∨ i = 32 ∨ i = 33 ∨ i = 52 ∨ i = 96

omit [DecidableEq ι] in
theorem InputFields.keep (h : InputFields C m) (hr : Preserves C.N C.R P Q m n)
    (hp : ∀ j, constants j → ¬P j) (hq : ∀ d, 2 ≤ d → d ≤ 4 → ¬Q d) :
    InputFields C n := by
  constructor
  · rw [hr.reg 0 (by decide) (hp _ (by unfold constants;decide))];exact h.capacity
  · exact (hr.reg 8 (by decide) (hp _ (by unfold constants;decide))).trans h.scale
  · exact (hr.reg 9 (by decide) (hp _ (by unfold constants;decide))).trans h.horizon
  · exact (hr.reg 10 (by decide) (hp _ (by unfold constants;decide))).trans h.count
  · rw [hr.reg 11 (by decide) (hp _ (by unfold constants;decide))];exact h.cube
  · rw [hr.reg 12 (by decide) (hp _ (by unfold constants;decide))];exact h.sixth
  · rw [hr.reg 32 (by decide) (hp _ (by unfold constants;decide))];exact h.level
  · rw [hr.reg 33 (by decide) (hp _ (by unfold constants;decide))];exact h.mark
  · exact (hr.reg 52 (by decide) (hp _ (by unfold constants;decide))).trans h.rows
  · exact (hr.reg 96 (by decide) (hp _ (by unfold constants;decide))).trans h.base
  · intro j
    rw [hr.col 3 (by decide) (hq _ (by decide) (by decide)) (small_slot (C.tags j) _)]
    exact h.start j
  · intro j
    rw [hr.col 4 (by decide) (hq _ (by decide) (by decide)) (small_slot (C.tags j) _)]
    exact h.stop j
  · intro j
    rw [hr.col 2 (by decide) (hq _ (by decide) (by decide)) (small_slot (C.tags j) _)]
    exact h.height j
  · intro j
    rw [hr.col 4 (by decide) (hq _ (by decide) (by decide)) (small_slot (C.tags j) _)]
    exact h.limit j

omit [DecidableEq ι] in
theorem Config.length (C : Config ι B) (hx : xs.Nodup) : xs.length ≤ C.N :=
  Cohort.cohort_length hx (fun i _ => C.tags i)

omit [DecidableEq ι] in
theorem Config.room (C : Config ι B) (hx : xs.Nodup) (hz : z ≤ 1) :
    (C.s:ℚ)*(z + (xs.map C.X.height).sum) ≤ B := by
  have hh (ys : List ι) : (ys.map C.X.height).sum ≤ (ys.length:ℚ) := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_comm]
      exact add_le_add ih ((C.X.height_le_peak i).trans C.small.peak)
  have he : (xs.map C.X.height).sum ≤ C.N :=
    (hh xs).trans (Nat.cast_le.mpr (C.length hx))
  apply (mul_le_mul_of_nonneg_left (add_le_add hz he) (Nat.cast_nonneg C.s)).trans
  exact_mod_cast C.sums

omit [DecidableEq ι] in
theorem InputFields.ends (h : InputFields C m) (xs : List ι) :
    Endpoints C.X C.tag xs C.w m :=
  ⟨C.unit,fun i _ => h.start i,fun i _ => h.stop i⟩

omit [DecidableEq ι] in
theorem InputFields.first (h : InputFields C m) (i : ι) : m (loc 3 (C.tag i)) ≤ C.H :=
  ((h.start i).le (h.stop i) C.unit).mpr (C.X.valid i).le |>.trans (h.limit i)

end DSA.RAM.Grouping
