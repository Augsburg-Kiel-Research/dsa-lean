/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPorts

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

theorem smallPort (o : Fin 3) (t : Fin 8) (ht : t < 5) : start o t < 51 :=
  (by decide : ∀ o t, t < 5 → start o t < 51) o t ht

theorem bigPort (o : Fin 3) (t : Fin 8) (ht : 5 ≤ t) : 128 ≤ start o t :=
  (by decide : ∀ o t, 5 ≤ t → 128 ≤ start o t) o t ht

theorem at_one (ht : t < 5) : width l k R t = 1 := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := (by decide : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) t
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction

theorem separate (hx : afterTmp N R ≤ x) (hi : i < width l k R t)
    (hj : 51 ≤ j) (hj' : j < 128) : j ≠ cell (side b x) o t i := by
  unfold cell side
  unfold afterTmp basePtr loc at hx
  by_cases ht : t < 5
  · rw [at_one ht] at hi
    have := smallPort o t ht
    split <;> omega
  · have := bigPort o t (le_of_not_gt ht)
    omega

theorem untouched (hx : afterTmp N R ≤ x)
    (hj : 51 < j) (hj' : j < 128) : ¬target (side b x) l k R j := by
  rintro (rfl|⟨t,i,hi,h⟩)
  · omega
  · exact separate hx hi hj.le hj' h

theorem disjoint (hx : afterTmp N R ≤ x) (hl : l ≤ N) (hk : k ≤ N)
    (hi : i < width l k R t) :
    ¬target (side b x) l k R (cell (side (!b) x) o t i) := by
  rintro (e|⟨u,j,hj,e⟩)
  · exact separate hx hi le_rfl (by decide) e.symm
  · have hi' := below (a := 0) (o := o) hl hk hi
    have hj' := below (a := 0) (o := 0) hl hk hj
    unfold afterTmp at hx
    unfold cell at *
    cases b <;> simp only [Bool.not_true,Bool.not_false,side,ite_true,Bool.false_eq_true,ite_false] at e <;> omega

/-- Only fields used by the source frame, the row count and stack pointer
must be available to calculate the three nonconstant transfer lengths. -/
structure Plan (N R l k x : ℕ) (b : Bool) (o : Fin 3) (m : Mem) : Prop where
  room : afterTmp N R ≤ x
  small : l ≤ N
  few : k ≤ N
  pointer : m 57 = x
  rows : m 52 = R+1
  todo : m (side (!b) x + start o 3) = l
  old : m (side (!b) x + start o 4) = k

theorem Plan.stable (h : Plan N R l k x b o m) (g : Area (target (side b x) l k R) m n) :
    Plan N R l k x b o n := by
  refine ⟨h.room,h.small,h.few,(g _ (untouched h.room (by decide) (by decide))).trans h.pointer,
    (g _ (untouched h.room (by decide) (by decide))).trans h.rows,?_,?_⟩
  · exact (g _ (disjoint (o := o) (t := 3) (i := 0) h.room h.small h.few
      (by change 0 < 1; decide))).trans h.todo
  · exact (g _ (disjoint (o := o) (t := 4) (i := 0) h.room h.small h.few
      (by change 0 < 1; decide))).trans h.old

theorem Plan.term (h : Plan N R l k x b o m) (t : Fin 8) :
    Term B I m (spanOf (!b) o t) (width l k R t) := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := (by decide : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) t
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact lit 1
  · exact lit 1
  · exact lit 1
  · exact lit 1
  · exact lit 1
  · exact ((term_ptr _ h.pointer).add (lit (start o 3))).get h.todo
  · exact ((term_ptr _ h.pointer).add (lit (start o 4))).get h.old
  · exact register h.rows

theorem Plan.bound (h : Plan N R l k x b o m) (hm : Small B m) (t : Fin 8) :
    width l k R t ≤ B := by
  have ha := h.rows ▸ hm 52
  have hl := h.todo ▸ hm _
  have hk := h.old ▸ hm _
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := (by decide : ∀ t : Fin 8, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7) t
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [width] <;> omega

end Frames
end DSA.RAM.Grouping
