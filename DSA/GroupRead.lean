/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupBoard

@[expose] public section

set_option maxRecDepth 3500
namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}

variable {tag : ι ↪ ℕ} {u : ι} {v : Mem} {N R : ℕ} {xs : List ι}

/-- Bound the workspace touched by the whole first-fit pass. -/
def Protected (R N j : ℕ) :=
  j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 4 ∧ j ≠ 6 ∧
  (∀ l ≤ R+1, j ≠ loc 0 l) ∧ (∀ i < N, j ≠ loc 1 i)

def Preserved (R N : ℕ) (m n : Mem) := ∀ j, Protected R N j → n j = m j

theorem protected_col (R N : ℕ) {c : ℕ} (h : 2 ≤ c) (h' : c < 32) (i : ℕ) :
    Protected R N (loc c i) := by
  unfold Protected loc
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩ <;> intros <;> omega

theorem protected_five (R N : ℕ) : Protected R N 5 := by
  unfold Protected loc
  refine ⟨by decide,by decide,by decide,by decide,by decide,?_,?_⟩ <;> intros <;> omega

theorem Preserved.trans (h : Preserved R N m n) (h' : Preserved R N n v) :
    Preserved R N m v := fun j hj => (h' j hj).trans (h j hj)

theorem Preserved.step (h : Preserved R N m n) (a : ℕ) :
    Preserved R N m (write n 6 a) :=
  fun j hj => (write_ne hj.2.2.2.2.1 ..).trans (h j hj)

theorem Preserved.cap (h : Preserved R N m n) : n 0 = m 0 := by
  apply h
  unfold Protected loc
  exact ⟨by decide,by decide,by decide,by decide,by decide,by intros;omega,by intros;omega⟩

structure Feed (X : Instance ι) (s N B : ℕ) (tag : ι ↪ ℕ) (xs : List ι) (m : Mem) : Prop where
  length : m 5 = xs.length
  labels : ∀ i (hi : i < xs.length), m (loc 5 i) = tag xs[i]
  bound : ∀ i ∈ xs, tag i < N
  heights : ∀ i ∈ xs, Code s (X.height i) (m (loc 2 (tag i)))
  short : ∀ i ∈ xs, m (loc 2 (tag i)) ≤ B

theorem Feed.keep (h : Feed X s N B tag xs m) (hr : Preserved R N m n) :
    Feed X s N B tag xs n := by
  refine ⟨(hr _ (protected_five ..)).trans h.length,?_,h.bound,?_,?_⟩
  · intro j hj
    exact (hr _ (protected_col _ _ (by decide : 2 ≤ 5) (by decide) j)).trans (h.labels j hj)
  · intro i hi
    rw [hr _ (protected_col _ _ (by decide : 2 ≤ 2) (by decide) _)]
    exact h.heights i hi
  · intro i hi
    rw [hr _ (protected_col _ _ (by decide : 2 ≤ 2) (by decide) _)]
    exact h.short i hi

def pick :=
  set (.lit 4) (.get (addr 5 (reg 5 - (reg 6 + E.lit 1)))) ▷
  set (.lit 2) (.get (addr 2 (reg 4)))

def picked (m : Mem) (i : ℕ) := write (write m 4 i) 2 (m (loc 2 i))

theorem pick_spec (I : Words) (h : Feed X s N B tag xs m) (hn : N ≤ B)
    (hi : i < xs.length) (hj : m 6 = i)
    (he : xs[xs.length-(i+1)]'((by omega)) = u) :
    Runs B I pick m (picked m (tag u)) 2 ∧ tag u < N ∧ Code s (X.height u) (m (loc 2 (tag u))) := by
  have hu : u ∈ xs := he ▸ List.getElem_mem (l := xs) (n := xs.length-(i+1)) (by omega)
  have hl := h.labels (xs.length-(i+1)) (by omega)
  rw [he] at hl
  have ht := (register (B := B) (I := I) h.length).sub ((register hj).add (lit 1)) hi
  have hp := ((at_loc ht 5).get hl).assign 4 ((h.bound u hu).trans_le hn).le
  have hx : Term B I (write m 4 (tag u)) (reg 4) (tag u) := register (write_eq ..)
  have hy := ((at_loc hx 2).get (write_ne (by unfold loc;omega : loc 2 (tag u) ≠ 4) ..)).assign 2
    (h.short u hu)
  have hg := hp.seq hy
  exact ⟨hg,h.bound u hu,h.heights u hu⟩

end DSA.RAM.Grouping
