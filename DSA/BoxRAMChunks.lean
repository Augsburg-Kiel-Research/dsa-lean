/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMExecute

@[expose] public section
namespace DSA.RAM.UnitHeap
open Box Box.Fast
variable {n a b s k i j d W : ℕ} {xs ys zs : List ℕ} {gs ps : List (List ℕ)} {X : Instance ℕ}

/-- Only the last batch of the alternating procedure can be short. -/
def Regular (b : ℕ) : List (List ℕ) → Prop
  | [] => True
  | g::gs => 0 < g.length ∧ g.length ≤ b ∧ (gs ≠ [] → g.length = b) ∧ Regular b gs

theorem regular_append (hb : 0 < b) (h : Regular b gs)
    (hf : gs ≠ [] → b*s ≤ xs.length) :
    Regular b (batches b s xs ++ gs) := by
  induction s generalizing xs with
  | zero => exact h
  | succ s ih =>
    rw [batches]
    split
    · exact h
    · rename_i hn
      have hh := Nat.pos_of_ne_zero (show xs.length ≠ 0 by simpa using hn)
      rw [List.cons_append,Regular,List.length_take]
      refine ⟨by omega,by omega,?_,ih (by
        intro h'
        have := hf h'
        rw [Nat.mul_succ] at this
        rw [List.length_drop]
        omega)⟩
      intro hne
      by_cases hl : b ≤ xs.length
      · omega
      have he : gs = [] := by
        by_contra ht
        have := hf ht
        rw [Nat.mul_succ] at this
        omega
      have hd : xs.drop b = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd,he] at hne
      cases s <;> simp [batches] at hne

theorem strips_empty (b s n : ℕ) (A D : Box.Order ℕ) :
    strips b s n A D [] = [] := by
  induction n generalizing A D with
  | zero => rfl
  | succ n ih =>
    have hv (A : Box.Order ℕ) : A.sort [] = [] := List.Perm.eq_nil (A.perm [])
    simp only [strips,hv,List.take_nil,List.drop_nil,ih,List.append_nil]
    cases s <;> simp [batches]

theorem regular_strips (hb : 0 < b) (s n : ℕ) (A D : Box.Order ℕ) (xs : List ℕ) :
    Regular b (strips b s n A D xs) := by
  induction n generalizing A D xs with
  | zero => trivial
  | succ n ih =>
    rw [strips]
    refine regular_append hb (ih D A _) ?_
    intro hne
    rw [(D.perm _).length_eq,List.length_take]
    by_contra h
    have hh : (A.sort xs).drop (b*s) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hh,strips_empty] at hne
    contradiction

theorem regular_cohort (X : Instance ℕ) (hb : 0 < b) (s : ℕ) (xs : List ℕ) :
    Regular b (cohort X b s xs).ordinary := regular_strips hb _ _ _ _ _

theorem Regular.count (h : Regular b gs) (hb : 0 < b) :
    (gs.flatten.length + (b-1)) / b = gs.length := by
  induction gs with
  | nil => simp [Nat.div_eq_of_lt (by omega : b-1 < b)]
  | cons g gs ih =>
    rw [Regular] at h
    rw [List.flatten_cons,List.length_append,List.length_cons]
    by_cases he : gs = []
    · rw [he,List.flatten_nil,List.length_nil,add_zero]
      apply Nat.div_eq_of_lt_le <;> simp only [List.length_nil,zero_add,one_mul,add_mul] <;> omega
    · rw [h.2.2.1 he,add_assoc,Nat.add_div_left _ hb,ih h.2.2.2]

theorem Regular.short (h : Regular b gs) : gs.length ≤ gs.flatten.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [Regular] at h
    rw [List.flatten_cons,List.length_append,List.length_cons]
    have := ih h.2.2.2
    omega

end DSA.RAM.UnitHeap
