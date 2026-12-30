/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupDuplicate

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}

theorem collect_take (X : Instance ι) (f : ι → ℕ) (mass : ℕ → ℚ)
    (hi : i < xs.length) :
    let j := f xs[i]
    let p := collect X f mass (xs.take i)
    collect X f mass (xs.take (i+1)) = Function.update p j (p j + X.height xs[i]) := by
  simp only [collect,List.take_succ_eq_append_getElem hi,List.foldl_append,List.foldl_cons,
    List.foldl_nil]

theorem collect_bound (X : Instance ι) (f : ι → ℕ) (mass : ℕ → ℚ) (xs : List ι) (j : ℕ) :
    collect X f mass xs j ≤ mass j + (xs.map X.height).sum := by
  induction xs generalizing mass with
  | nil => simp [collect]
  | cons u xs ih =>
    rw [collect,List.foldl_cons,← collect,List.map_cons,List.sum_cons,← add_assoc]
    apply (ih _).trans
    apply add_le_add_left
    by_cases h : j = f u
    · subst j;rw [Function.update_self]
    rw [Function.update_of_ne h]
    exact le_add_of_nonneg_right (X.pos _).le

theorem collect_prefix (X : Instance ι) (f : ι → ℕ) (mass : ℕ → ℚ) (xs : List ι)
    (i j : ℕ) : collect X f mass (xs.take i) j ≤ mass j + (xs.map X.height).sum := by
  apply (collect_bound ..).trans
  apply add_le_add_right
  have he : ((xs.take i).map X.height).sum + ((xs.drop i).map X.height).sum =
      (xs.map X.height).sum := by rw [← List.sum_append,← List.map_append,List.take_append_drop]
  have hn : 0 ≤ ((xs.drop i).map X.height).sum := List.sum_nonneg fun x hx => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact (X.pos _).le
  exact (le_add_of_nonneg_right hn).trans_eq he

def labelAt (a : ℕ) := E.get (addr a (reg 51))
def rowAt (a : ℕ) := E.get (addr 1 (labelAt a))
def loadAt (a d : ℕ) := addr d (rowAt a)
def addLoad (a d : ℕ) :=
  set (loadAt a d) (E.get (loadAt a d) + E.get (addr 2 (labelAt a)))

def gather (a b d : ℕ) := scan 51 (reg b) (addLoad a d)

structure Gathering (a b d : ℕ) : Prop where
  src : a < 32
  dst : d < 32
  head : b < 128
  away : b ≠ 51
  sep : a ≠ d
  row : 1 ≠ d
  height : 2 ≠ d
  length : Fit (reg b)
  index : Fit (loadAt a d)
  plus : Fit (E.get (loadAt a d) + E.get (addr 2 (labelAt a)))

structure Loads (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι) (f : ι → ℕ)
    (mass : ℕ → ℚ) (s k B a b : ℕ) (m : Mem) : Prop where
  col : Column m a b tag xs
  rows : ∀ i ∈ xs, m (loc 1 (tag i)) = f i
  bound : ∀ i ∈ xs, f i < k
  heights : ∀ i ∈ xs, Code s (X.height i) (m (loc 2 (tag i)))
  short : xs.length ≤ B
  room : ∀ j < k, (s:ℚ)*(mass j + (xs.map X.height).sum) ≤ B

theorem Loads.keep (h : Loads X tag xs f mass s k B a b m)
    (l : Gathering a b d) (hw : Area (moved (loc d) k) m n) :
    Loads X tag xs f mass s k B a b n := by
  refine ⟨⟨(hw _ (moved.reg _ _ l.head l.away)).trans h.col.len,
    h.col.arr.keep hw (fun i _ => moved.col l.dst l.src l.sep _ _)⟩,?_,h.bound,?_,h.short,h.room⟩
  · intro j hj
    rw [hw _ (moved.col l.dst (by decide) l.row _ _)]
    exact h.rows _ hj
  · intro j hj
    rw [hw _ (moved.col l.dst (by decide) l.height _ _)]
    exact h.heights _ hj

end DSA.RAM.Grouping
