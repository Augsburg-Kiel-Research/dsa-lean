/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.NearUnit

@[expose] public section

/-!
# Endpoint ranks and rounded heights

Both endpoint types use the same order. Equal endpoints get equal
ranks, so a departure at an arrival time still frees its address.
-/
namespace DSA.Near

variable {ι β : Type} [Fintype ι] [LinearOrder β]

def rank (v : ι → β) (i : ι) := (Finset.univ.filter fun j => v j < v i).card

theorem rank_lt (v : ι → β) (i : ι) : rank v i < Fintype.card ι := by
  rw [← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.filter_subset _ _,fun h => by
    have := Finset.mem_filter.mp (h (Finset.mem_univ i))
    exact (lt_irrefl _ this.2)⟩

theorem rank_strict (v : ι → β) {i j : ι} : rank v i < rank v j ↔ v i < v j := by
  constructor
  · intro h
    by_contra! h'
    exact h.not_ge (Finset.card_le_card fun _ hm => by
      obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hu,hl.trans_le h'⟩)
  · intro h
    apply Finset.card_lt_card
    refine ⟨fun _ hm => ?_,fun hn => ?_⟩
    · obtain ⟨hu,hl⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hu,hl.trans h⟩
    · have hnot := Finset.mem_filter.mp (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))
      exact lt_irrefl _ hnot.2

open Machine Machine.Boxing Box.Sharp

variable {n : ℕ} (X : Instance (Fin n)) (d : ℕ)

def ends : Fin n ⊕ Fin n → ℚ := Sum.elim X.start X.stop
def left (i : Fin n) := rank (ends X) (.inl i)
def right (i : Fin n) := rank (ends X) (.inr i)
def step := unit (tallest (rows X)) n d
def size (i : Fin n) := ⌈X.height i / step X d⌉₊

theorem left_lt_right (i j : Fin n) : left X i < right X j ↔ X.start i < X.stop j :=
  rank_strict (ends X)

theorem right_lt (i : Fin n) : right X i < 2*n := by
  simpa [right,Fintype.card_sum,two_mul] using rank_lt (ends X) (.inr i)

theorem step_pos : 0 < step X d := unit_pos _ _ _

theorem size_pos (i : Fin n) : 0 < size X d i :=
  Nat.ceil_pos.mpr (div_pos (X.pos i) (step_pos X d))

theorem size_le (hd : 0 < d) (i : Fin n) : size X d i ≤ 32*n*d :=
  integer_bound (Nat.zero_lt_of_lt i.isLt) hd (X.pos i) (height_le_tallest X i)

def compact : Instance (Fin n) where
  start i := left X i
  stop i := right X i
  height i := size X d i
  pos i := by exact_mod_cast size_pos X d i
  valid i := by exact_mod_cast (left_lt_right X i i).mpr (X.valid i)

theorem compact_integral : (compact X d).Integral (size X d) := fun _ => rfl

theorem compact_meet (i j : Fin n) : (compact X d).Meet i j ↔ X.Meet i j := by
  simp only [Instance.Meet,compact,Nat.cast_lt,left_lt_right]

theorem size_sandwich (i : Fin n) :
    X.height i ≤ step X d * (compact X d).height i ∧
    step X d * (compact X d).height i ≤ X.height i + step X d := by
  have hp := step_pos X d
  change X.height i ≤ step X d * ⌈X.height i / step X d⌉₊ ∧
    step X d * ⌈X.height i / step X d⌉₊ ≤ X.height i + step X d
  refine ⟨(div_le_iff₀' hp).mp (Nat.le_ceil _),?_⟩
  apply (mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
    (div_nonneg (X.pos i).le hp.le)).le hp.le).trans_eq
  rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']

end DSA.Near
