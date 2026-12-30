/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupStackRAM
public import DSA.GroupConcat

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}
variable {history : History ι} {R N : ℕ} {P Q : ℕ → Prop} {rs : List ι}

theorem Column.retain (h : Column m a b tag xs) (ha : Area P m n) (hb : ¬P b)
    (hc : ∀ i < xs.length, ¬P (loc a i)) : Column n a b tag xs :=
  ⟨(ha _ hb).trans h.len,h.arr.keep ha hc⟩

theorem Vector.retain (h : Vector m a k s mass) (ha : Area P m n)
    (hc : ∀ i < k, ¬P (loc a i)) : Vector n a k s mass := by
  intro i hi
  rw [ha _ (hc _ hi)]
  exact h i hi

theorem Column.past (h : Column m a b tag xs) (ha : Area (moved (loc d) k) m n)
    (hs : a < 32) (hd : d < 32) (he : a ≠ d) (hb : b < 128) (hb' : b ≠ 51) :
    Column n a b tag xs :=
  h.retain ha (moved.reg _ _ hb hb') (fun _ _ => moved.col hd hs he _ _)

structure Stock (X : Instance ι) (tag : ι ↪ ℕ) (xs : List ι) (f : ι → ℕ)
    (mass : ℕ → ℚ) (s k B : ℕ) (m : Mem) : Prop where
  size : m 52 = k
  data : Vector m 24 k s mass
  rows : ∀ i ∈ xs, m (loc 1 (tag i)) = f i
  bound : ∀ i ∈ xs, f i < k
  heights : ∀ i ∈ xs, Code s (X.height i) (m (loc 2 (tag i)))
  short : xs.length ≤ B
  room : ∀ j < k, (s:ℚ)*(mass j + (xs.map X.height).sum) ≤ B

theorem Stock.retain (h : Stock X tag xs f mass s k B m) (ha : Area P m n) (h52 : ¬P 52)
    (hc : ∀ i < k, ¬P (loc 24 i)) (hr : ∀ i ∈ xs, ¬P (loc 1 (tag i)))
    (hw : ∀ i ∈ xs, ¬P (loc 2 (tag i))) :
    Stock X tag xs f mass s k B n := by
  refine ⟨(ha 52 h52).trans h.size,h.data.retain ha hc,?_,h.bound,?_,h.short,h.room⟩
  · exact fun i hi => (ha _ (hr i hi)).trans (h.rows i hi)
  · intro i hi
    rw [ha _ (hw i hi)]
    exact h.heights i hi

theorem Stock.loads (h : Stock X tag xs f mass s k B m) (hc : Column m a b tag xs) :
    Loads X tag xs f mass s k B a b m :=
  ⟨hc,h.rows,h.bound,h.heights,h.short,h.room⟩

theorem Stock.filter (h : Stock X tag xs f mass s k B m) (p : ι → Bool) :
    Stock X tag (xs.filter p) f mass s k B m := by
  refine ⟨h.size,h.data,fun i hi => h.rows i (List.mem_filter.mp hi).1,
    fun i hi => h.bound i (List.mem_filter.mp hi).1,
    fun i hi => h.heights i (List.mem_filter.mp hi).1,
    (List.length_filter_le _ _).trans h.short,?_⟩
  have he : ((xs.filter p).map X.height).sum ≤ (xs.map X.height).sum := by
    clear h
    induction xs with
    | nil => simp
    | cons i xs ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons]
      split
      · rw [List.map_cons,List.sum_cons]
        exact add_le_add_right ih _
      · exact ih.trans (le_add_of_nonneg_left (X.pos _).le)
  exact fun j hj => (mul_le_mul_of_nonneg_left (add_le_add_right he _) (by positivity)).trans
    (h.room j hj)

theorem Stock.suppress (h : Stock X tag xs f mass s k B m)
    (ha : Area (moved (loc d) l) m n) (hd : d < 32) (h1 : 1 ≠ d)
    (h2 : 2 ≠ d) (h24 : 24 ≠ d) : Stock X tag xs f mass s k B n :=
  h.retain ha (moved.reg _ _ (by decide) (by decide))
    (fun _ _ => moved.col hd (by decide) h24 _ _) (fun _ _ => moved.col hd (by decide) h1 _ _)
    (fun _ _ => moved.col hd (by decide) h2 _ _)

end DSA.RAM.Grouping
