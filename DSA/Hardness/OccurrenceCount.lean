/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Occurrence

@[expose] public section

/-!
## Exact incidence bound and violated clauses

A copy occurs once at its original position, once per outgoing
dart and twice per incoming dart. The only violated implications
are directed darts from a true copy to a false one.
-/

namespace DSA.Hardness.Triples.Occurrence
open Finset
variable {M V D : ℕ}

def original (F : Formula M V) (b : Fin (M*3) → Bool) :=
  univ.filter (fun c : Fin M => ∀ j, b (point (c,j)) ≠ F.want (c,j))

namespace Graph
variable {F : Formula M V} (G : Graph F D)

def broken (b : Fin (M*3) → Bool) :=
  univ.filter (fun e : Dart M D => b (point e.1) = true ∧ b (point (G.wire e).1) = false)

theorem bounded : G.copy.Bounded (1+3*D) := by
  intro v
  obtain ⟨i,rfl⟩ := (@point M).surjective v
  let out (d : Fin D) : Occ (M+M*3*D) := (index (.inr (i,d)),0)
  let into (p : Fin D × Fin 2) : Occ (M+M*3*D) :=
    (index (.inr (G.wire.symm (i,p.1))),p.2.succ)
  let base : Occ (M+M*3*D) := (index (.inl i.1),i.2)
  have sub : (univ.filter (fun r => G.copy.var r = point i)) ⊆
      insert base (univ.image out ∪ univ.image into) := by
    rintro ⟨k,j⟩ h
    obtain ⟨r,rfl⟩ := (@index M D).surjective k
    have e := (mem_filter.mp h).2
    rcases r with c | a
    · rw [copy_var_original] at e
      have eq := point.injective e
      subst i
      exact mem_insert_self _ _
    · rw [copy_var_edge] at e
      apply mem_insert_of_mem
      by_cases hj : j = 0
      · rw [ite_eq_left hj] at e
        have eq := point.injective e
        subst i j
        exact mem_union_left _ (mem_image.mpr ⟨a.2,mem_univ _,rfl⟩)
      · rw [ite_eq_right hj] at e
        have eq := point.injective e
        subst i
        obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
        exact mem_union_right _ (mem_image.mpr ⟨((G.wire a).2,j),mem_univ _,
          by simp [into]⟩)
  refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
  have h := (card_union_le (univ.image out) (univ.image into)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [card_univ,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  omega

theorem yes {a : Fin V → Bool} (ha : F.Satisfies a) :
    G.copy.Satisfies (fun k => a (F.var (point.symm k))) := by
  intro k
  obtain ⟨r,rfl⟩ := (@index M D).surjective k
  rcases r with c | e
  · obtain ⟨j,hj⟩ := ha c
    exact ⟨j,by simp [hj]⟩
  · cases h : a (F.var e.1) with
    | false => exact ⟨0,by simp [h]⟩
    | true => exact ⟨1,by simp [G.same,h]⟩

private theorem edge_bad (b : Fin (M*3) → Bool) (e : Dart M D) :
    (∀ j, b (G.copy.var (index (.inr e),j)) ≠ G.copy.want (index (.inr e),j)) ↔
      b (point e.1) = true ∧ b (point (G.wire e).1) = false := by
  constructor
  · intro h
    exact ⟨by simpa using h 0,by simpa using h 1⟩
  · rintro ⟨h,k⟩ j
    by_cases hj : j = 0 <;> simp [h,k,hj]

theorem violated_eq (b : Fin (M*3) → Bool) :
    (G.copy.violated b).card = (original F b).card + (G.broken b).card := by
  rw [Formula.violated,original,broken,card_filter,card_filter,card_filter,
    ← Equiv.sum_comp (@index M D),Fintype.sum_sum_type]
  simp only [copy_var_original,copy_want_original,G.edge_bad]

end Graph
end DSA.Hardness.Triples.Occurrence
