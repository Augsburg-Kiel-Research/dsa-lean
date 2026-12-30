/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupFilterRAM

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e f g : ℕ} {ys : List ι} {test : Exact.Guard} {pred : ι → Bool} {lo hi : ℕ}
open DSA.Box (active)

def startWord := E.get (addr 3 (reg 42))
def stopWord := E.get (addr 4 (reg 42))
def atCut := conjunction (branch .lessEqual startWord (reg 38)) (branch .less (reg 38) stopWord)
def beforeCut := branch .lessEqual stopWord (reg 38)
def afterCut := branch .less (reg 38) startWord

def whole (lo hi : ℕ) :=
  conjunction (branch .lessEqual startWord (reg lo)) (branch .lessEqual (reg hi) stopWord)

def part (lo hi : ℕ) :=
  conjunction (conjunction (branch .less (reg lo) stopWord) (branch .less startWord (reg hi)))
    (negate (whole lo hi))

structure Endpoints (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι) (w : ℕ) (m : Mem) : Prop where
  pos : 0 < w
  start : ∀ i ∈ xs, Code w (X.start i) (m (loc 3 (tag i)))
  stop : ∀ i ∈ xs, Code w (X.stop i) (m (loc 4 (tag i)))

structure KeyPair (B : ℕ) (I : Words) (m : Mem) (w : ℕ) (x y : ℚ) : Prop where
  pos : 0 < w
  left : Term B I m startWord (m (loc 3 (m 42)))
  right : Term B I m stopWord (m (loc 4 (m 42)))
  first : Code w x (m (loc 3 (m 42)))
  last : Code w y (m (loc 4 (m 42)))

theorem Endpoints.keys (B : ℕ) (I : Words) (h : Endpoints X tag xs w m)
    (hu : u ∈ xs) (he : m 42 = tag u) :
    KeyPair B I m w (X.start u) (X.stop u) := by
  have ht := register (B := B) (I := I) (rfl : m 42 = m 42)
  refine ⟨h.pos,(at_loc ht 3).get rfl,(at_loc ht 4).get rfl,?_,?_⟩
  · rw [he];exact h.start _ hu
  · rw [he];exact h.stop _ hu

theorem Endpoints.keep {P : ℕ → Prop} (h : Endpoints X tag xs w m) (hr : Area P m n)
    (hl : ∀ i ∈ xs, ¬P (loc 3 (tag i))) (hu : ∀ i ∈ xs, ¬P (loc 4 (tag i))) :
    Endpoints X tag xs w n := by
  refine ⟨h.pos,?_,?_⟩
  · intro j hj
    rw [hr _ (hl _ hj)];exact h.start j hj
  · intro j hj
    rw [hr _ (hu _ hj)];exact h.stop j hj

theorem Endpoints.pass (h : Endpoints X tag xs w m) (hr : Area (Pass d r k) m n)
    (hd : 4 < d) (hd' : d < 32) (hr' : r < 128) :
    Endpoints X tag xs w n :=
  h.keep hr (fun _ _ => Pass.col (by decide) hd' (by omega) hr' _ _)
    (fun _ _ => Pass.col (by decide) hd' (by omega) hr' _ _)

theorem KeyPair.cut (h : KeyPair B I m w (X.start u) (X.stop u))
    (hc : Code w p (m 38)) : Checks B I m atCut (active X p u = true) 2 := by
  have t := register (B := B) (I := I) (rfl : m 38 = m 38)
  exact ((h.left.le t).and (t.lt h.right)).congr (by
    rw [h.first.le hc h.pos,hc.lt h.last h.pos,active,decide_eq_true_eq];rfl)

theorem KeyPair.before (h : KeyPair B I m w (X.start u) (X.stop u))
    (hc : Code w p (m 38)) :
    Checks B I m beforeCut ((!(active X p u) && firstSide X p u) = true) 1 := by
  have t := register (B := B) (I := I) (rfl : m 38 = m 38)
  apply (h.right.le t).congr
  rw [h.last.le hc h.pos]
  simp [active,Instance.Active,firstSide]
  have := X.valid u
  grind

theorem KeyPair.after (h : KeyPair B I m w (X.start u) (X.stop u))
    (hc : Code w p (m 38)) :
    Checks B I m afterCut ((!(active X p u) && !(firstSide X p u)) = true) 1 := by
  have t := register (B := B) (I := I) (rfl : m 38 = m 38)
  apply (t.lt h.left).congr
  rw [hc.lt h.first h.pos]
  simp [active,Instance.Active,firstSide]
  have := X.valid u
  grind

end DSA.RAM.Grouping
