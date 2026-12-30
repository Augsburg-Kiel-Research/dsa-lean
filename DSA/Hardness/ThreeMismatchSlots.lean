/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeArrayTime

@[expose] public section

/-!
# Immediate neighbors of a wall in time

A cell of a wall that was occupied one slot before its arrival must
have been in a block ending at this row event. The same argument at
departure identifies its column, except for the six short end pieces.
The observations are per cell and do not assume that a single block
covers the entire wall.
-/

namespace DSA.Hardness.Three.Array
open Finset

variable {u H : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {y : Job u I → ℕ}

theorem initial_apart (hp : (tape u hu S).Packed y H) {a b : Block u} (ne : a ≠ b) :
    Spacing.Separate (y (initial a)) 32 (y (initial b)) 32 :=
  hp.apart ((initial_active S hu a 0).mpr (Nat.zero_le _))
    ((initial_active S hu b 0).mpr (Nat.zero_le _)) (fun e => ne (Sum.inl.inj e))

theorem long_apart (hp : (tape u hu S).Packed y H) {a b : Long u} (ne : a ≠ b) :
    Spacing.Separate (y (final a)) 32 (y (final b)) 32 := by
  have act (i : Long u) := (final_active S hu i (afterTests u S + 2*u)).mpr
    ⟨Nat.add_lt_add_left i.val.1.isLt _,le_rfl⟩
  exact hp.apart (act a) (act b) (by simpa [final] using ne)

theorem wall_apart (hp : (tape u hu S).Packed y H) {a b : Cell u} (ne : a ≠ b) :
    Spacing.Separate (y (wall a)) 5 (y (wall b)) 5 := by
  have act (i : Cell u) := (wall_active S hu i (2*u)).mpr
    ⟨i.1.isLt,by unfold afterTests beginTests; omega⟩
  exact hp.apart (act a) (act b) (by simpa [wall] using ne)

def longCells (y : Job u I → ℕ) : Finset ℕ :=
  univ.biUnion (fun b : Long u => Ico (y (final b)) (y (final b)+32))

def edgeCells (y : Job u I → ℕ) : Finset ℕ :=
  univ.biUnion (fun b : Bool × Fin 3 => Ico (y (edge b)) (y (edge b)+edgeSize b.2))

theorem edgeCells_card (y : Job u I → ℕ) : (edgeCells y).card ≤ 32 := by
  unfold edgeCells
  refine card_biUnion_le.trans_eq ?_
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left,Fintype.sum_prod_type,
    Fintype.sum_bool,Fin.sum_univ_three]
  rfl

private theorem stops_at_row {j : Job u I} {r : Row u}
    (e : (tape u hu S).stop j = r.val+1) :
    ∃ b : Block u, b.1 = r ∧ j = initial b := by
  rcases j with b | c | x | i | x | b | x
  · exact ⟨b,Fin.ext (Nat.succ.inj e),rfl⟩
  all_goals simp only [tape,stop,afterTests,beginTests] at e
  all_goals omega

private theorem starts_at_column {j : Job u I} {r : Row u}
    (e : (tape u hu S).start j = afterTests u S+r.val+1) :
    (∃ b : Long u, b.val.1 = r ∧ j = final b) ∨ ∃ b : Bool × Fin 3, j = edge b := by
  rcases j with b | c | x | i | x | b | x
  · simp only [tape,start] at e; omega
  · simp only [tape,start,afterTests,beginTests] at e; omega
  · simp only [tape,start,afterTests,beginTests] at e; omega
  · have := S.valid i
    have := S.endBy i
    simp only [tape,start,afterTests] at e
    omega
  · simp only [tape,start] at e; omega
  · exact .inl ⟨b,Fin.ext (Nat.add_left_cancel (Nat.succ.inj e)),rfl⟩
  · exact .inr ⟨x,rfl⟩

variable [Fintype I]

theorem row_cover (hp : (tape u hu S).Packed y H) {c : Cell u} {x : ℕ}
    (hx : x ∈ Ico (y (wall c)) (y (wall c)+5))
    (occ : x ∈ (tape u hu S).occupied y c.1.val) :
    ∃ b : Block u, b.1 = c.1 ∧ x ∈ Ico (y (initial b)) (y (initial b)+32) := by
  obtain ⟨j,hj,hlo,hhi⟩ := Prefix.mem_occupied.mp occ
  have neq : j ≠ wall c := by
    intro e
    subst j
    exact (Nat.lt_irrefl _) ((wall_active S hu c _).mp hj).1
  have absent : ¬ (tape u hu S).Active j (c.1.val+1) := by
    intro active
    have wallLive := (wall_active S hu c (c.1.val+1)).mpr
      ⟨Nat.lt_succ_self _,by unfold afterTests beginTests; omega⟩
    have sep := hp.apart active wallLive neq
    change y j + (tape u hu S).height j ≤ y (wall c) ∨ y (wall c) + 5 ≤ y j at sep
    have := mem_Ico.mp hx
    omega
  have e : (tape u hu S).stop j = c.1.val+1 := by unfold Prefix.Active at *; omega
  obtain ⟨b,hb,rfl⟩ := stops_at_row e
  exact ⟨b,hb,mem_Ico.mpr ⟨hlo,hhi⟩⟩

theorem column_cover (hp : (tape u hu S).Packed y H) {c : Cell u} {x : ℕ}
    (hx : x ∈ Ico (y (wall c)) (y (wall c)+5))
    (occ : x ∈ (tape u hu S).occupied y (afterTests u S+c.2.val+1))
    (avoids : x ∉ edgeCells y) :
    ∃ b : Long u, b.val.1 = c.2 ∧ x ∈ Ico (y (final b)) (y (final b)+32) := by
  obtain ⟨j,hj,hlo,hhi⟩ := Prefix.mem_occupied.mp occ
  have neq : j ≠ wall c := by
    intro e
    subst j
    exact (Nat.not_succ_le_self _) ((wall_active S hu c _).mp hj).2
  have absent : ¬ (tape u hu S).Active j (afterTests u S+c.2.val) := by
    intro active
    have wallLive := (wall_active S hu c (afterTests u S+c.2.val)).mpr
      ⟨by unfold afterTests beginTests; omega,le_rfl⟩
    have sep := hp.apart active wallLive neq
    change y j + (tape u hu S).height j ≤ y (wall c) ∨ y (wall c) + 5 ≤ y j at sep
    have := mem_Ico.mp hx
    omega
  have e : (tape u hu S).start j = afterTests u S+c.2.val+1 := by
    unfold Prefix.Active at *
    omega
  rcases starts_at_column e with ⟨b,hb,rfl⟩ | ⟨b,rfl⟩
  · exact ⟨b,hb,mem_Ico.mpr ⟨hlo,hhi⟩⟩
  · exact (avoids (mem_biUnion.mpr ⟨b,mem_univ _,mem_Ico.mpr ⟨hlo,hhi⟩⟩)).elim

end DSA.Hardness.Three.Array
