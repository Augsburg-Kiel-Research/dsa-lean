/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRecipe

@[expose] public section

/-!
# Ranked endpoints in the persistent input columns
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

def Labels (n : ℕ) (xs : List ℕ) := ∀ i ∈ xs, i < n

theorem Labels.sublist (h : Labels n xs) (hy : ys.Sublist xs) : Labels n ys :=
  fun i hi => h i (hy.subset hi)

theorem Labels.perm (h : Labels n xs) (hy : ys.Perm xs) : Labels n ys :=
  fun i hi => h i (hy.mem_iff.mp hi)

theorem Labels.filter (h : Labels n xs) (p : ℕ → Bool) : Labels n (xs.filter p) :=
  h.sublist List.filter_sublist

theorem Labels.append (h : Labels n xs) (h' : Labels n ys) : Labels n (xs++ys) :=
  fun i hi => (List.mem_append.mp hi).elim (h i) (h' i)

def fields (n : ℕ) (f : ℕ → ℕ) := (List.range n).map f

structure Columns (l r : ℕ → ℕ) (n W : ℕ) (m : Mem) : Prop where
  left : Vector m 128 (fields n l)
  right : Vector m 129 (fields n r)
  count : m 130 = n
  width : m 131 = W

structure Input (B W n : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ) (m : Mem) : Prop
    extends Columns l r n W m where
  ranked : Recover.Ranked X l r
  labels : n ≤ W
  space : W ≤ B
  cap : ∀ i < n, l i < W ∧ r i ≤ W

theorem Input.preserve (h : Input B W n X l r m) (hg : Grew S m t k)
    (hs : ∀ i, 128 ≤ i → i ≤ 131 → ¬ S i) :
    Input B W n X l r t :=
  ⟨⟨hg.vector h.left (hs _ (by decide) (by decide)),hg.vector h.right (hs _ (by decide) (by decide)),
    (hg.vars _ (by decide) (hs _ (by decide) (by decide))).trans h.count,
    (hg.vars _ (by decide) (hs _ (by decide) (by decide))).trans h.width⟩,
    h.ranked,h.labels,h.space,h.cap⟩

theorem Input.read (h : Input B W n X l r m) (ht : ReadOnly m t) :
    Input B W n X l r t :=
  ⟨⟨ht.vector h.left,ht.vector h.right,(ht.vars _ (by decide)).trans h.count,
    (ht.vars _ (by decide)).trans h.width⟩,h.ranked,h.labels,h.space,h.cap⟩

theorem Input.small (h : Input B W n X l r m) (hx : Labels n xs) :
    ∀ i ∈ xs, i ≤ B := fun i hi => (hx i hi).le.trans (h.labels.trans h.space)

theorem Input.short (h : Input B W n X l r m) (hx : Labels n xs) : Marks.short l r W xs :=
  fun i hi => ⟨(h.cap i (hx i hi)).1.le,(h.cap i (hx i hi)).2⟩

theorem Vector.field {f : ℕ → ℕ} (h : Vector m a (fields n f))
    (he : Term B I m e i) (hi : i < n) :
    Term B I m (UnitHeap.entry a e) (f i) := by
  have hh := h.entry he (by simp [fields,hi])
  simpa [fields] using hh

def pairs (a : ℕ) : Recipe :=
  ⟨E.lit 2 * length a,fun i =>
    let p := entry a (i / E.lit 2)
    .less (i % E.lit 2) (E.lit 1) (.val (entry 128 p)) (.val (entry 129 p))⟩

theorem pairs_stop (l r : ℕ → ℕ) (hi : j < xs.length) :
    (Marks.pairs l r xs)[2*j+1]'(by rw [Marks.pairs_length];omega) = r xs[j] := by
  induction xs generalizing j with
  | nil => simp at hi
  | cons i xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hh : j < xs.length := by simpa using hi
      simpa only [Marks.pairs_cons,Nat.mul_succ,List.getElem_cons_succ] using ih hh

theorem pairs_spec (h : Input B W n X l r m) (hx : Vector m a xs) (hl : Labels n xs)
    (I : Words) : Describes B I m (pairs a) (Marks.pairs l r xs) := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hj
    have hh := h.cap i (hl i hi)
    have := h.space
    simp at hj
    omega
  · intro t ht
    rw [Marks.pairs_length]
    exact (lit 2).mul (ht.vector hx).length
  · intro i hi t ht e he
    have hi' : i < 2*xs.length := by simpa [Marks.pairs_length] using hi
    have hk : i/2 < xs.length := by omega
    have hv := (ht.vector hx).entry (he.div (lit 2) (by decide)) hk
    have hm := he.mod (lit 2) (by decide)
    have hu := hl _ (List.getElem_mem hk)
    by_cases hh : i%2 < 1
    · have hp : (Marks.pairs l r xs)[i] = l xs[i/2] := by
        have h₁ := Marks.pairs_start l r hk
        simpa only [show 2*(i/2) = i by omega] using h₁
      rw [hp]
      exact .yes hm (lit 1) hh (.val ((ht.vector h.left).field hv hu))
    · have hp : (Marks.pairs l r xs)[i] = r xs[i/2] := by
        have h₁ := pairs_stop l r hk
        simpa only [show 2*(i/2)+1 = i by omega] using h₁
      rw [hp]
      exact .no hm (lit 1) (by omega) (.val ((ht.vector h.right).field hv hu))

end DSA.RAM.UnitHeap
