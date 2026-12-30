/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FrontTime

@[expose] public section

/-!
# Size of intermediate prefix lists

The printing algorithm also runs on a zero unit. We bound every
intermediate list on all inputs, without relying on feasibility of
the corresponding geometric instance.
-/

namespace DSA.Hardness.Wire.Front

open Spacing.Division (Kind size)

def Small (t a : ℕ) (u : Item) :=
  u.1 ≤ t+1 ∧ u.2.1 ≤ t+1 ∧ u.2.2.1 ≤ 21*a

theorem small_start (h a : ℕ) (u : Item) (hu : u ∈ start h a) : Small (5*h) a u := by
  rcases List.mem_append.mp hu with hu | hu
  · obtain rfl := List.mem_singleton.mp hu
    simp only [Small,root]
    omega
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    have := List.mem_range.mp hi
    simp only [Small,due]
    omega
  obtain ⟨⟨i,k⟩,hp,rfl⟩ := List.mem_map.mp hu
  have := List.mem_range.mp (List.mem_product.mp hp).1
  cases k <;> simp only [Small,entry,Head.Timed.birth,releaseAt,size] <;> omega

theorem small_grow {t a b : ℕ} {l : List Item} (hb : b ≤ a)
    (h : ∀ u ∈ l, Small t a u) (u : Item) (hu : u ∈ grow t b l) :
    Small (t+8) a u := by
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    have := h v hv
    simp only [Small,old] at *
    split_ifs <;> omega
  obtain ⟨⟨v,k⟩,_,rfl⟩ := List.mem_map.mp hu
  have limits : Prefix.arrival k ≤ 5 ∧ Prefix.leaving k ≤ 5 ∧ size k.val ≤ 21 := by
    rcases k with ⟨k,hk⟩
    cases k <;> first | contradiction | simp [Prefix.arrival,Head.Timed.birth,Prefix.leaving,size]
  have sz := Nat.mul_le_mul limits.2.2 hb
  simp only [Small,child]
  split_ifs <;> omega

private theorem product_length {α β : Type} (l : List α) (m : List β) :
    (l.product m).length = l.length*m.length := List.length_product _ _

theorem length_start (h a : ℕ) : (start h a).length = 1+9*h := by
  simp [start,kinds,product_length]
  omega

theorem length_grow (t b : ℕ) (l : List Item) :
    (grow t b l).length ≤ 8*l.length := by
  have := List.length_filter_le (active t) l
  simp only [grow,List.length_append,List.length_map,product_length,
    show pieces.length = 7 from rfl]
  omega

theorem stages (h a i : ℕ) :
    let s := step^[i] (initial h a)
    s.1 = 5*h+8*i ∧ s.2.1 ≤ a ∧ s.2.2.length ≤ 8^i*(1+9*h) ∧
      ∀ u ∈ s.2.2, Small s.1 a u := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply,initial,pow_zero,one_mul,Nat.mul_zero,Nat.add_zero]
    exact ⟨trivial,le_rfl,(length_start h a).le,small_start h a⟩
  | succ i ih =>
    let s := step^[i] (initial h a)
    obtain ⟨t,b,m,g⟩ := ih
    rw [Function.iterate_succ_apply']
    have hv : s.2.1 / 3 ≤ a := (Nat.div_le_self _ _).trans b
    refine ⟨?_,hv,?_,small_grow hv g⟩
    · simp only [step,t]; omega
    · have h' := (length_grow s.1 (s.2.1/3) s.2.2).trans (Nat.mul_le_mul_left 8 m)
      rw [pow_succ',Nat.mul_assoc 8]
      exact h'

end DSA.Hardness.Wire.Front
