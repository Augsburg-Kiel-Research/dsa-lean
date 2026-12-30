/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.NearLift
public import DSA.IntegerReduction

@[expose] public section

/-!
# Exact search in the reduced instance

This is a functional specification with a count of candidate extensions.
The count sums even the capacities after the first success. It does not
by itself pay for data access.
-/
namespace DSA.Near
open Machine

def readRow (xs : List Row) (i : ℕ) := xs[i]?.getD (0,1,1)

def read (n : ℕ) (xs : List Row) : Instance (Fin n) where
  start i := (readRow xs i).1
  stop i := let r := readRow xs i
            if r.1 < r.2.1 then r.2.1 else r.1 + 1
  height i := let h := (readRow xs i).2.2
              if 0 < h then h else 1
  valid i := by dsimp; split <;> linarith
  pos i := by dsimp; split <;> linarith

variable {n : ℕ}

theorem read_rows (X : Instance (Fin n)) : read n (rows X) = X := by
  have hr (i : Fin n) : readRow (rows X) i = (X.start i,X.stop i,X.height i) := by
    simp [readRow,rows,i.isLt]
  have hs : (read n (rows X)).start = X.start := by funext i; simp [read,hr]
  have ht : (read n (rows X)).stop = X.stop := by funext i; simp [read,hr,X.valid i]
  have hh : (read n (rows X)).height = X.height := by funext i; simp [read,hr,X.pos i]
  cases X
  unfold read at *
  congr 1

def heights (Z : Instance (Fin n)) (i : Fin n) := ⌈Z.height i⌉₊

def solve (Z : Instance (Fin n)) : List ℚ :=
  match Z.exactSearch (heights Z) (List.finRange n) with
  | none => []
  | some (_,y) => List.ofFn fun i => (y i : ℚ)

def count (Z : Instance (Fin n)) :=
  Z.allTrials (heights Z) (⌈Z.peak⌉₊ ^ 2) (List.finRange n)

def solveRows (xs : List Row) := solve (read xs.length xs)
def countRows (xs : List Row) := count (read xs.length xs)

theorem solve_spec (Z : Instance (Fin n)) {h : Fin n → ℕ} (hi : Z.Integral h) :
    (∃ (y : Fin n → ℚ) (C : ℝ), solveRows (rows Z) = List.ofFn y ∧
        Z.Approx 1 (fun i => (y i : ℝ)) C) ∧
    countRows (rows Z) ≤ (⌈Z.peak⌉₊ ^ 2 + 1) * (n * (⌈Z.peak⌉₊ ^ 2 + 1) ^ ⌈Z.peak⌉₊) := by
  have hl : (rows Z).length = n := by simp [rows]
  have hi' : Z.Integral (heights Z) := by
    intro i
    simp [heights,hi i]
  rw [solveRows,countRows,hl,read_rows]
  constructor
  · obtain ⟨C,y,he,hy,ho⟩ := hi'.search (List.nodup_finRange _) (by simp)
    refine ⟨fun i => y i,C,?_,?_,?_⟩
    · simp [solve,he]
    · simpa only [Rat.cast_natCast] using hy
    · intro T ht
      simpa using ho T ht
  · simpa [count] using hi'.trials (List.nodup_finRange n)

end DSA.Near
