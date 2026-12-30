/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

@[expose] public section

/-!
# Checking a placement on binary records

A witness lists one bottom for each occurrence. The checker verifies
the length before combining the two lists. The indices in the pair
test distinguish occurrences with equal lifetime, height and address.
-/
namespace DSA.Machine

open Turing.MultiTapeTM

abbrev Placed := (Row × ℚ) × ℕ
abbrev Candidate := ℚ × List Row × List ℚ

def placedCode := encProd (encProd rowCode encRat) encUnary
def candidateCode := encProd encRat (encProd (encList rowCode) outputCode)

def inRange (H : ℚ) (u : Placed) : Bool :=
  decide (0 ≤ u.1.2) && decide (u.1.2 + u.1.1.2.2 ≤ H)

def compatible (u v : Placed) : Bool :=
  decide (u.2 = v.2) ||
  decide (u.1.1.2.1 ≤ v.1.1.1) || decide (v.1.1.2.1 ≤ u.1.1.1) ||
  decide (u.1.2 + u.1.1.2.2 ≤ v.1.2) || decide (v.1.2 + v.1.1.2.2 ≤ u.1.2)

def test (H : ℚ) (l : List Placed) : Bool :=
  decide (0 ≤ H) && l.all (inRange H) && l.all fun u => l.all (compatible u)

def check (p : Candidate) : Bool :=
  decide (p.2.1.length = p.2.2.length) && test p.1 (p.2.1.zip p.2.2).zipIdx

variable {n : ℕ} (X : Instance (Fin n)) (y : Fin n → ℚ) (H : ℚ)

def entry (i : Fin n) : Placed := (((X.start i, X.stop i, X.height i), y i), i.val)

theorem entries : ((rows X).zip (List.ofFn y)).zipIdx = List.ofFn (entry X y) := by
  apply List.ext_getElem (by simp [rows])
  intro i h₁ h₂
  simp [rows, entry]

theorem inRange_iff (i : Fin n) : inRange H (entry X y i) ↔
    0 ≤ (y i : ℝ) ∧ (y i : ℝ) + X.height i ≤ H := by
  simp only [inRange,entry,Bool.and_eq_true, Rat.cast_nonneg, Rat.cast_le,← Rat.cast_add (α := ℝ)]
  exact and_congr (decide_eq_true_iff) (decide_eq_true_iff)

theorem compatible_iff (i j : Fin n) :
    compatible (entry X y i) (entry X y j) ↔
      (i ≠ j → X.Meet i j →
        (y i : ℝ) + X.height i ≤ y j ∨ (y j : ℝ) + X.height j ≤ y i) := by
  simp only [compatible, entry, Bool.or_eq_true, decide_eq_true_eq,
    ← Fin.ext_iff, Instance.Meet, ← Rat.cast_add (α := ℝ), Rat.cast_le]
  by_cases e : i = j
  · simp [e]
  by_cases h : X.start i < X.stop j
  · by_cases g : X.start j < X.stop i
    · simp [e,h,g,h.not_ge,g.not_ge]
      exact or_congr (decide_eq_true_iff) (decide_eq_true_iff)
    · simp [e,g,le_of_not_gt g]
  · simp [e,h,le_of_not_gt h]

theorem check_iff : check (H, rows X, List.ofFn y) ↔
    X.Fits (fun i => (y i : ℝ)) H := by
  have hh : (rows X).length = (List.ofFn y).length := by simp [rows]
  simp only [check, hh, decide_true, Bool.true_and, entries, test, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, inRange_iff, compatible_iff]
  constructor
  · rintro ⟨⟨h0,h⟩,hp⟩
    exact ⟨by exact_mod_cast h0,fun i => (h i).1,fun i => (h i).2,hp⟩
  · intro h
    exact ⟨⟨by exact_mod_cast h.nonneg,fun i => ⟨h.bottom i,h.top i⟩⟩,h.sep⟩

open Turing.MultiTapeTM.ComputableInPolyTime

set_option maxHeartbeats 1500000 in
theorem inRange_time : ComputableInPolyTime (fun p : ℚ × Placed => inRange p.1 p.2)
    (encProd encRat placedCode) encBool := by
  unfold inRange placedCode rowCode
  fun_prop

set_option maxHeartbeats 1500000 in
theorem compatible_time : ComputableInPolyTime (fun p : Placed × Placed => compatible p.1 p.2)
    (encProd placedCode placedCode) encBool := by
  unfold compatible placedCode rowCode
  fun_prop

theorem test_time : ComputableInPolyTime (fun p : ℚ × List Placed => test p.1 p.2)
    (encProd encRat (encList placedCode)) encBool := by
  have one : ComputableInPolyTime (fun p : List Placed × Placed => p.1.all (compatible p.2))
      (encProd (encList placedCode) placedCode) encBool :=
    allWith compatible_time (snd _ _) (fst _ _)
  exact bool_and' (bool_and' (rat_le' (const 0) (fst _ _))
    (allWith inRange_time (fst _ _) (snd _ _))) (allWith one (snd _ _) (snd _ _))

theorem check_time : ComputableInPolyTime check candidateCode encBool := by
  let e := encProd (encList rowCode) outputCode
  have xs : ComputableInPolyTime (fun p : Candidate => p.2.1) candidateCode (encList rowCode) :=
    (fst _ _).comp (snd encRat e)
  have ys : ComputableInPolyTime (fun p : Candidate => p.2.2) candidateCode (encList encRat) :=
    (snd _ _).comp (snd encRat e)
  have pair := (zipIdx (encProd rowCode encRat)).comp ((zip rowCode encRat).comp (xs.prod ys))
  have hl := unary_decide_eq ((length rowCode).comp xs) ((length encRat).comp ys)
  exact bool_and' hl (test_time.comp ((fst encRat e).prod pair))

end DSA.Machine
