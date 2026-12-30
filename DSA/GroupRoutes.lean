/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupTestsOld

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {test : Exact.Guard} {pred : ι → Bool} {lo hi : ℕ}
open DSA.Box (active)

/-- The pending list in column 16 splits into active, left and right.
The history in column 19 already includes this node's new residuals. -/
def cohortAt := select 16 43 6 13 atCut

theorem cohortAt_spec (I : Words) (h : Source X tag xs w B 16 43 m)
    (hc : Code w p (m 38)) :
    ∃ n, Runs B I cohortAt m n (selectCost xs.length 2) ∧
      Kept m 6 13 xs.length tag (xs.filter (active X p)) n := by
  apply h.select I (by constructor <;> decide) (by decide)
  intro n i hi hn
  exact hi.cut (by rw [hn 38 (by decide) (by decide)];exact hc)

def leftOf := select 16 43 17 44 beforeCut

theorem leftOf_spec (I : Words) (h : Source X tag xs w B 16 43 m)
    (hc : Code w p (m 38)) :
    ∃ n, Runs B I leftOf m n (selectCost xs.length 1) ∧
      Kept m 17 44 xs.length tag (xs.filter (fun i => !(active X p i) && firstSide X p i)) n := by
  apply h.select I (by constructor <;> decide) (by decide)
  intro n i hi hn
  exact hi.before (by rw [hn 38 (by decide) (by decide)];exact hc)

def rightOf := select 16 43 18 45 afterCut

theorem rightOf_spec (I : Words) (h : Source X tag xs w B 16 43 m)
    (hc : Code w p (m 38)) :
    ∃ n, Runs B I rightOf m n (selectCost xs.length 1) ∧
      Kept m 18 45 xs.length tag (xs.filter (fun i => !(active X p i) && !(firstSide X p i))) n := by
  apply h.select I (by constructor <;> decide) (by decide)
  intro n i hi hn
  exact hi.after (by rw [hn 38 (by decide) (by decide)];exact hc)

def leftMoves := select 19 46 20 47 (part 30 38)

theorem leftMoves_spec (I : Words) (h : Source X tag xs w B 19 46 m)
    (hl : Code w α (m 30)) (hr : Code w β (m 38)) :
    ∃ n, Runs B I leftMoves m n (selectCost xs.length 4) ∧
      Kept m 20 47 xs.length tag (xs.filter (moves X α β)) n := by
  apply h.select I (by constructor <;> decide) (by decide)
  intro n i hi hn
  exact hi.part (lo := 30) (hi := 38)
    (by rw [hn 30 (by decide) (by decide)];exact hl)
    (by rw [hn 38 (by decide) (by decide)];exact hr)

def leftFixed := select 19 46 21 48 (whole 30 38)

theorem leftFixed_spec (I : Words) (h : Source X tag xs w B 19 46 m)
    (hl : Code w α (m 30)) (hr : Code w β (m 38)) :
    ∃ n, Runs B I leftFixed m n (selectCost xs.length 2) ∧
      Kept m 21 48 xs.length tag (xs.filter (fixed X α β)) n := by
  apply h.select I (by constructor <;> decide) (by decide)
  intro n i hi hn
  exact hi.whole (lo := 30) (hi := 38)
    (by rw [hn 30 (by decide) (by decide)];exact hl)
    (by rw [hn 38 (by decide) (by decide)];exact hr)

def rightMoves := select 19 46 22 49 (part 38 31)

theorem rightMoves_spec (I : Words) (h : Source X tag xs w B 19 46 m)
    (hl : Code w α (m 38)) (hr : Code w β (m 31)) :
    ∃ n, Runs B I rightMoves m n (selectCost xs.length 4) ∧
      Kept m 22 49 xs.length tag (xs.filter (moves X α β)) n := by
  apply h.select I (by constructor <;> decide) (by decide)
  intro n i hi hn
  exact hi.part (lo := 38) (hi := 31)
    (by rw [hn 38 (by decide) (by decide)];exact hl)
    (by rw [hn 31 (by decide) (by decide)];exact hr)

def rightFixed := select 19 46 23 50 (whole 38 31)

theorem rightFixed_spec (I : Words) (h : Source X tag xs w B 19 46 m)
    (hl : Code w α (m 38)) (hr : Code w β (m 31)) :
    ∃ n, Runs B I rightFixed m n (selectCost xs.length 2) ∧
      Kept m 23 50 xs.length tag (xs.filter (fixed X α β)) n := by
  apply h.select I (by constructor <;> decide) (by decide)
  intro n i hi hn
  exact hi.whole (lo := 38) (hi := 31)
    (by rw [hn 38 (by decide) (by decide)];exact hl)
    (by rw [hn 31 (by decide) (by decide)];exact hr)

end DSA.RAM.Grouping
