/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSplit

@[expose] public section

/-!
# A layer of disjoint comparisons

The two inputs of a comparison layer are already sorted. Their
counts below any threshold differ by at most one. After the first
pair is compared, the same invariant holds for the two tails.
-/
namespace DSA.RAM.Network
variable {α : Type} (v : α → ℚ)

def layer : List α → List α → List α
  | [],ys => ys
  | x::xs,[] => x::xs
  | x::xs,y::ys =>
    if v x < v y then x :: y :: layer xs ys else y :: x :: layer xs ys

def almost (xs ys : List α) :=
  ∀ t, below v t xs ≤ below v t ys+1 ∧ below v t ys ≤ below v t xs+1

theorem layer_perm (xs ys : List α) : (layer v xs ys).Perm (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [layer]
  | cons x xs ih =>
    cases ys with
    | nil => simp [layer]
    | cons y ys =>
      have h := ((ih ys).cons y).trans List.perm_middle.symm
      rw [layer]
      split
      · exact h.cons x
      · exact (List.Perm.swap _ _ _).trans (h.cons x)

variable {v} {x y : α} {xs ys : List α}

theorem almost.swap (h : almost v xs ys) : almost v ys xs := fun t => (h t).symm

theorem almost.other (h : almost v (x::xs) (y::ys)) (hy : ordered v (y::ys))
    (hx : ordered v (x::xs)) : ∀ i ∈ xs, v y ≤ v i := by
  intro i hi
  by_contra! hlt
  have hh := positive_below hi hlt
  have he := none_below (v := v) (xs := y::ys) (t := v y)
    (by simpa using (cons_order.mp hy).1)
  have hc := (h (v y)).1
  rw [count_cons,ite_eq_left (((cons_order.mp hx).1 i hi).trans_lt hlt)] at hc
  omega

theorem almost.one (h : almost v (x::xs) (y::ys)) (hx : ordered v (x::xs)) (t : ℚ) :
    below v t xs ≤ below v t ys + 1 := by
  by_cases he : v x < t
  · have hh := (h t).1
    rw [count_cons,ite_eq_left he,count_cons] at hh
    split at hh <;> omega
  · have hh : below v t xs = 0 := none_below (fun i hi =>
      (not_lt.mp he).trans ((cons_order.mp hx).1 _ hi))
    omega

theorem layer_order (hx : ordered v xs) (hy : ordered v ys) (h : almost v xs ys) :
    ordered v (layer v xs ys) := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih =>
    cases ys with
    | nil => exact hx
    | cons y ys =>
      have ht := ih (cons_order.mp hx).2 (cons_order.mp hy).2
        (fun t => ⟨h.one hx t,h.swap.one hy t⟩)
      have xl (i : α) (hi : i ∈ layer v xs ys) : v x ≤ v i := by
        rcases List.mem_append.mp ((layer_perm _ _ _).mem_iff.mp hi) with hi|hi
        · exact (cons_order.mp hx).1 i hi
        · exact h.swap.other hx hy i hi
      have yl (i : α) (hi : i ∈ layer v xs ys) : v y ≤ v i := by
        rcases List.mem_append.mp ((layer_perm _ _ _).mem_iff.mp hi) with hi|hi
        · exact h.other hy hx i hi
        · exact (cons_order.mp hy).1 i hi
      rw [layer]
      split
      · rename_i he
        exact cons_order.mpr ⟨by simpa using And.intro he.le xl,cons_order.mpr ⟨yl,ht⟩⟩
      · rename_i he
        exact cons_order.mpr ⟨by simpa using And.intro (not_lt.mp he) yl,cons_order.mpr ⟨xl,ht⟩⟩

end DSA.RAM.Network
