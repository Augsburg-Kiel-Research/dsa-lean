/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRoute

@[expose] public section

/-!
# Filtering the inherited intervals by their two returned flags
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

def used := branch .equal (entry 142 (E.lit 1 + E.lit 2 * reg 1)) (E.lit 1)
def varies := branch .equal (entry 142 (E.lit 2 + E.lit 2 * reg 1)) (E.lit 1)
def takeMarks := keep 141 147 (conjunction used varies)
def activated := keep 139 148 used

theorem flag_left (l r : ℕ → ℕ) (xs : List ℕ) (hi : i < ys.length) :
    (flags l r xs ys)[1+2*i]'(by rw [flags_length];omega) = (Marks.status l r ys[i] xs).used.toNat := by
  let f := fun j => (Marks.status l r j xs).used.toNat
  let g := fun j => (Marks.status l r j xs).varies.toNat
  simp only [add_comm 1,flags,List.getElem_cons_succ]
  exact Marks.pairs_start f g hi

theorem flag_right (l r : ℕ → ℕ) (xs : List ℕ) (hi : i < ys.length) :
    (flags l r xs ys)[2+2*i]'(by rw [flags_length];omega) = (Marks.status l r ys[i] xs).varies.toNat := by
  let f := fun j => (Marks.status l r j xs).used.toNat
  let g := fun j => (Marks.status l r j xs).varies.toNat
  simp only [add_comm 2,flags,List.getElem_cons_succ]
  exact pairs_stop f g hi

theorem checks_used (hf : Vector m 142 (flags l r xs ys))
    (hi : i < ys.length) (hj : Term B I m (reg 1) i) :
    Checks B I m used ((Marks.status l r ys[i] xs).used = true) 1 := by
  have he := (hf.entry ((lit 1).add ((lit 2).mul hj)) (by rw [flags_length];omega)).eq
    (flag_left l r xs hi)
  exact (he.equal (lit 1)).congr (by cases (Marks.status l r ys[i] xs).used <;> decide)

theorem checks_varies (hf : Vector m 142 (flags l r xs ys))
    (hi : i < ys.length) (hj : Term B I m (reg 1) i) :
    Checks B I m varies ((Marks.status l r ys[i] xs).varies = true) 1 := by
  have he := (hf.entry ((lit 2).add ((lit 2).mul hj)) (by rw [flags_length];omega)).eq
    (flag_right l r xs hi)
  exact (he.equal (lit 1)).congr (by cases (Marks.status l r ys[i] xs).varies <;> decide)

theorem takeMarks_spec (hy : Vector m 141 ys) (hf : Vector m 142 (flags l r xs ys))
    (hw : ∀ i ∈ ys, i ≤ B) (I : Words) :
    Produces B I takeMarks m (keepCost ys.length 2) (dest 147)
      (fun t => Vector t 147 (Marks.selected l r xs ys)) := by
  refine keep_spec hy hw ?_
  intro i hi t ht hj _
  exact ((checks_used (ht.vector hf) hi hj).and (checks_varies (ht.vector hf) hi hj)).congr
    (by simp)

def seed (l r : ℕ → ℕ) (xs ys : List ℕ) :=
  Marks.starts l xs :: Marks.pairs l r (Marks.selected l r xs ys)
def seedRecipe := append (single (entry 142 (E.lit 0))) (pairs 147)
def seeds := make 149 seedRecipe

theorem seeds_spec (h : Input B W n X l r m)
    (hf : Vector m 142 (flags l r xs ys))
    (hsel : Vector m 147 (Marks.selected l r xs ys))
    (hx : Labels n xs) (hy : Labels n ys) (I : Words) :
    Produces B I seeds m (makeCost seedRecipe (seed l r xs ys).length) (dest 149)
      (fun t => Vector t 149 (seed l r xs ys)) := by
  have hs : Marks.starts l xs ≤ B := by
    unfold Marks.starts
    split
    · exact (h.cap _ (hx _ (List.getElem_mem _))).1.le.trans h.space
    · exact Nat.zero_le _
  have h₁ := single_spec (I:=I) (m:=m) (e:=entry 142 (E.lit 0))
    (fun t ht => (ht.vector hf).entry (lit 0) (by rw [flags_length];omega)) hs
  have h₂ := pairs_spec h hsel (hy.filter _) I
  exact make_spec (h₁.append h₂)

end DSA.RAM.UnitHeap
