/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# An explicit obstruction to recovering a perfect matching from a double cover

Every four-row block uses the words 000, 011, 101 and 110. One, two
or three remaining rows can be padded by isolated triples. We count a
row once in a block and twice outside the blocks.
-/

namespace DSA.Hardness.Parity
open Finset

private def word (g : Fin 3) (i : Fin 4) : Fin 2 :=
  if g = 0 then (if i < 2 then 0 else 1)
  else if g = 1 then (if i = 0 ∨ i = 2 then 0 else 1)
  else if i = 0 ∨ i = 3 then 0 else 1

private theorem collision : ∀ i j : Fin 4, ∃ g, word g i = word g j := by decide

private theorem balance : ∀ (g : Fin 3) (x : Fin 2),
    (∑ i, if word g i = x then 1 else 0 : ℕ) = 2 := by decide

variable {b r : ℕ}
private abbrev Row (b r : ℕ) := (Fin b × Fin 4) ⊕ Fin r
private abbrev Value (b r : ℕ) := (Fin b × Fin 2) ⊕ Fin r
private def coord (g : Fin 3) : Row b r → Value b r
  | .inl (j,i) => .inl (j,word g i)
  | .inr i => .inr i

private def weight : Row b r → ℕ
  | .inl _ => 1
  | .inr _ => 2

private theorem covers (g : Fin 3) (x : Value b r) :
    (∑ i : Row b r, if coord g i = x then weight i else 0) = 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases x with ⟨j,y⟩ | y
  · rw [sum_eq_single j]
    · simp [coord, weight, balance g y]
    · intro k _ hne
      simp [coord, hne]
    · simp
  · simp [coord, weight]

private def block : Row b r → Fin b ⊕ Fin r
  | .inl (j,_) => .inl j
  | .inr i => .inr i

private theorem same {i j : Row b r} (h : block i = block j) :
    ∃ g, coord g i = coord g j := by
  rcases i with ⟨i,u⟩ | i <;> rcases j with ⟨j,v⟩ | j <;> simp [block] at h
  · obtain ⟨g, hg⟩ := collision u v
    exact ⟨g, by simp [coord, h, hg]⟩
  · exact ⟨0, by rw [h]⟩

/-- For every list length there is an explicit double cover with a linear
matching deficit. The assertion includes the isolated padding triples. -/
theorem obstruction (m : ℕ) :
    ∃ (q : ℕ) (v : Fin 3 → Fin m → Fin q) (w : Fin m → ℕ),
      q ≤ m ∧ (∀ i, 1 ≤ w i ∧ w i ≤ 2) ∧
      (∀ g x, (∑ i, if v g i = x then w i else 0) = 2) ∧
      ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m / 4 ≤ q := by
  classical
  let b := m / 4
  let r := m % 4
  let e : Fin m ≃ Row b r := Fintype.equivOfCardEq (by
    simp [Row, b, r]; omega)
  let f : Value b r ≃ Fin (b*2+r) := Fintype.equivOfCardEq (by simp [Value])
  refine ⟨b*2+r, fun g i => f (coord g (e i)), fun i => weight (e i),
    by unfold b r; omega, ?_, ?_, ?_⟩
  · intro i
    change 1 ≤ weight (e i) ∧ weight (e i) ≤ 2
    cases e i <;> simp [weight]
  · intro g x
    obtain ⟨y,rfl⟩ := f.surjective x
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact (Fintype.sum_equiv e _ (fun j => if coord g j = y then weight j else 0)
      (fun _ => rfl)).trans (covers g y)
  · intro M hinj
    have H : Set.InjOn (fun i => block (e i)) ↑M := by
      intro i hi j hj he
      obtain ⟨g, hg⟩ := same he
      exact hinj g hi hj (congrArg f hg)
    have h := card_le_univ (M.image (fun i => block (e i)))
    rw [card_image_of_injOn H] at h
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    unfold b at *
    omega

end DSA.Hardness.Parity
