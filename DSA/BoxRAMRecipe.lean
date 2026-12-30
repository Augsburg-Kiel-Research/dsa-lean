/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMStable

@[expose] public section

/-!
# Assembly of vector records from fixed formulas

The static check covers every branch, including branches that
are not taken on a given input. Bounds on vector subscripts are
needed only for the branch that executes.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}

inductive Formula
  | val (e : E)
  | less (e f : E) (yes no : Formula)

namespace Formula

def render : Formula → Cmd
  | .val e => put e
  | .less e f y n => branch .less e f y.render n.render

def cost : Formula → ℕ
  | .val _ => 1
  | .less _ _ y n => 1 + max y.cost n.cost

def fit : Formula → Bool
  | .val e => decide (Fit e)
  | .less e f y n => decide (Fit e) && decide (Fit f) && y.fit && n.fit

inductive Gives (B : ℕ) (I : Words) (t : Mem) : Formula → ℕ → Prop
  | val {e : E} {x : ℕ} (he : Term B I t e x) : Gives B I t (.val e) x
  | yes {e f : E} {l r : Formula} {i j x : ℕ} (he : Term B I t e i) (hf : Term B I t f j)
      (h : i < j) (hy : Gives B I t l x) : Gives B I t (.less e f l r) x
  | no {e f : E} {l r : Formula} {i j x : ℕ} (he : Term B I t e i) (hf : Term B I t f j)
      (h : j ≤ i) (hn : Gives B I t r x) : Gives B I t (.less e f l r) x

theorem Gives.render {l : Formula} (h : Gives B I t l x) (hb : x ≤ B)
    (hf : l.fit = true) : Fills B I l.render t x l.cost := by
  induction h with
  | val he =>
    rw [fit] at hf
    exact fill he hb (of_decide_eq_true hf)
  | yes he hg hh _ ih =>
    simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact (he.lt hg hf.1.1.1 hf.1.1.2).use hh
      ((ih hb hf.1.2).weaken (le_max_left _ _))
  | no he hg hh _ ih =>
    simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at hf
    exact (he.lt hg hf.1.1.1 hf.1.1.2).miss (not_lt.mpr hh)
      ((ih hb hf.2).weaken (le_max_right _ _))

end Formula

structure Recipe where
  size : E
  part : E → Formula

def make (d : ℕ) (r : Recipe) := tab d r.size (r.part (reg 1)).render
def makeCost (r : Recipe) (n : ℕ) := tabCost n (r.part (reg 1)).cost

structure Describes (B : ℕ) (I : Words) (m : Mem) (r : Recipe) (xs : List ℕ) : Prop where
  bound : ∀ i ∈ xs, i ≤ B
  size : ∀ t, ReadOnly m t → Term B I t r.size xs.length
  part : ∀ i (hi : i < xs.length) t, ReadOnly m t → ∀ e, Term B I t e i →
    Formula.Gives B I t (r.part e) xs[i]

variable {r p : Recipe}

theorem make_spec (h : Describes B I m r xs) (hd : Slot d := by decide)
    (he : Fit r.size := by decide) (hf : (r.part (reg 1)).fit = true := by decide) :
    Produces B I (make d r) m (makeCost r xs.length) (dest d) (fun u => Vector u d xs) := by
  refine tab_spec (h.size m (ReadOnly.refl _)) ?_ hd he
  intro i hi t ht hi' _
  exact (h.part _ hi _ ht _ (register hi')).render (h.bound _ (List.getElem_mem _)) hf

def single (e : E) : Recipe := ⟨.lit 1,fun _ => .val e⟩
def vector (a : ℕ) : Recipe := ⟨length a,fun i => .val (entry a i)⟩
def append (r p : Recipe) : Recipe :=
  ⟨r.size+p.size,fun i => .less i r.size (r.part i) (p.part (i-r.size))⟩

theorem single_spec (h : ∀ t, ReadOnly m t → Term B I t e x) (hx : x ≤ B) :
    Describes B I m (single e) [x] := by
  refine ⟨by simpa,fun _ _ => lit 1,?_⟩
  intro i hi t ht _ _
  have he : i = 0 := by simpa using hi
  subst i
  exact .val (h t ht)

theorem Vector.describes (h : Vector m a xs) (hx : ∀ i ∈ xs, i ≤ B) :
    Describes B I m (vector a) xs :=
  ⟨hx,fun _ ht => (ht.vector h).length,fun _ hi _ ht _ he => .val ((ht.vector h).entry he hi)⟩

theorem Describes.append (h : Describes B I m r xs) (g : Describes B I m p ys) :
    Describes B I m (UnitHeap.append r p) (xs++ys) := by
  refine ⟨fun i hi => (List.mem_append.mp hi).elim (h.bound i) (g.bound i),?_,?_⟩
  · intro t ht
    rw [List.length_append]
    exact (h.size _ ht).add (g.size _ ht)
  · intro i hi t ht e he
    have hl := h.size t ht
    by_cases hv : i < xs.length
    · rw [List.getElem_append_left hv]
      exact .yes he hl hv (h.part _ hv t ht e he)
    · rw [List.getElem_append_right (by omega)]
      rw [List.length_append] at hi
      exact .no he hl (by omega) (g.part _ (by omega) t ht _ (he.sub hl (by omega)))

end DSA.RAM.UnitHeap
