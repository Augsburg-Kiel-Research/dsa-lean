/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.PrefixLoss

@[expose] public section

/-!
# Number of separating requests and available rooms

In the intended placement even block numbers are red. In another
placement the identities of the survivors, and thus their number,
are the same. We can count their distinct addresses even if they
abut or occur at the extreme ends of the strip.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J : Type} [Fintype J] (P : Prefix J) {m w H : ℕ} {y : J → ℕ}

theorem side_count (hp : P.Packed y H) (r : Bool) :
    (P.side y r).card = (univ.filter (fun j : P.Last => P.red j.val = r)).card :=
  card_image_of_injective _ (P.last_injective hp)

theorem blue_count (hp : P.Packed y H) (e : P.Last ≃ Fin (2*m-1))
    (hr : ∀ j, P.red j.val = true ↔ (e j).val%2 = 0) :
    (P.side y false).card = m-1 := by
  classical
  let f (i : Fin (m-1)) := e.symm ⟨2*i.val+1,by omega⟩
  have inj : Function.Injective f := by
    intro i j he
    have := congrArg (fun p => (e p).val) he
    simp [f] at this
    omega
  have eq : univ.filter (fun j : P.Last => P.red j.val = false) = univ.image f := by
    ext j
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨_,hj⟩
      have := hr j
      rw [hj] at this
      have hodd : (e j).val%2 ≠ 0 := fun h => Bool.false_ne_true (this.mpr h)
      refine ⟨⟨(e j).val/2, by omega⟩,mem_univ _,?_⟩
      apply e.injective
      unfold f
      rw [e.apply_symm_apply]
      apply Fin.ext
      simp only
      omega
    · rintro ⟨i,_,rfl⟩
      exact ⟨mem_univ _,by rw [← Bool.not_eq_true,hr];simp [f]⟩
  rw [P.side_count hp,eq,card_image_of_injective _ inj, card_univ,Fintype.card_fin]

theorem Gaps.card_le {B A : Finset ℕ} (g : Gaps H w B A) :
    A.card ≤ B.card + 1 := by
  have sub : A ⊆ Insert.insert 0 (B.image (· + w)) := by
    intro x hx
    rcases g.left _ hx with h | ⟨j,hj,h⟩
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_image.mpr ⟨j,hj,h⟩)
  exact (card_le_card sub).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

end DSA.Hardness.Prefix
