/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridWallScale
public import DSA.Hardness.GridTimeLoad

@[expose] public section

/-!
## A wall and the events on either side of its lifetime

If its rounded address is already occupied just before a wall starts,
the occupying job must be an initial block of its row. At departure
the same argument identifies a final block of its column, except for
the two short end jobs.
-/

namespace DSA.Hardness.Grid.WallGeometry
open Finset
variable {u a D : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u} {ha : 0 < a}
  {P : Middle u a S} {y : Job u I → ℕ}
local notation "T" => (tape hu ha P)
local notation "H" => (4*(2*u^2) + D/a)
local notation "w" => (fun c : Cell u => y (wall c) / a)
local notation "x" => (fun i : Block u => y (initial i) / a)
local notation "z" => (fun j : Long u => y (final j) / a)


theorem as_parent (P : Middle u a S) (i : I) (hi : S.start i = 0) :
    ∃ b, (P.parent b).val = i :=
  ⟨P.parent.symm ⟨i,hi⟩,congrArg Subtype.val (P.parent.apply_symm_apply ⟨i,hi⟩)⟩

private theorem outer_multiple {t : ℕ} (ht : t ≤ 2*u ∨ afterTests u S ≤ t) :
    ∀ j, (T).Active j t → a ∣ (T).height j := by
  rintro (b | c | i | c | j | r) act
  · exact dvd_mul_left _ _
  · exact dvd_refl _
  · change a ∣ S.height i
    have le : t ≤ 2*u := by
      have := S.endBy i
      have bound : t < 2*u+S.stop i := act.2
      unfold afterTests at ht
      omega
    obtain ⟨b,rfl⟩ := as_parent P i (early_test hu ha P i t le act)
    rw [P.size]
    exact dvd_mul_left _ _
  · exact dvd_refl _
  · exact dvd_mul_left _ _
  · exact dvd_mul_left _ _

private theorem stops_at_row {j : Job u I} {r : Row u}
    (e : (T).stop j = r.val+1) : ∃ b : Block u, b.1 = r ∧ j = initial b := by
  rcases j with b | c | i | c | f | k
  · exact ⟨b,Fin.ext (Nat.succ.inj e),rfl⟩
  · simp only [tape,stop,afterTests] at e; omega
  · have := S.valid i
    simp only [tape,stop] at e
    omega
  all_goals simp only [tape,stop,afterTests] at e; omega

private theorem starts_at_column {j : Job u I} {r : Row u}
    (e : (T).start j = afterTests u S+r.val+1) :
    (∃ b : Long u, b.val.1 = r ∧ j = final b) ∨ ∃ k : Bool, j = edge k := by
  rcases j with b | c | i | c | b | k
  · simp only [tape,start] at e; omega
  · simp only [tape,start,afterTests] at e; omega
  · have := issue_le P i
    have := S.valid i
    have := S.endBy i
    simp only [tape,start,afterTests] at e
    omega
  · simp only [tape,start] at e; omega
  · exact .inl ⟨b,Fin.ext (Nat.add_left_cancel (Nat.succ.inj e)),rfl⟩
  · exact .inr ⟨k,rfl⟩

def tips (y : Job u I → ℕ) (a : ℕ) :=
  univ.biUnion (fun k : Bool => Ico (y (edge k)/a) (y (edge k)/a+2))

theorem tips_card : (tips y a).card ≤ 4 := by
  refine card_biUnion_le.trans_eq ?_
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left,sum_const,card_univ,
    Fintype.card_bool,smul_eq_mul]

variable (hp : (tape hu ha P).Packed y (4*(2*u^2)*a+D))
include hp

theorem walls_inj : Function.Injective w := by
  intro c d h
  by_contra ne
  have act (b : Cell u) := wall_test hu ha P b 0 (Nat.zero_le _)
  have sep := scale_apart ha hp (act c) (act d) (by simpa [wall] using ne)
  change Spacing.Separate (y (wall c)/a) (a/a) (y (wall d)/a) (a/a) at sep
  change y (wall c)/a = y (wall d)/a at h
  rw [Nat.div_self ha] at sep
  rcases sep with h|h <;> omega

variable [Fintype I] in
theorem row_holes {t : ℕ} (ht : t ≤ 2*u) :
    (holes T y a H t).card = D/a :=
  holes_card ha hp (rows_full hu ha P t ht) (outer_multiple (.inl ht))

variable [Fintype I] in
theorem col_holes {t : ℕ} (ht : t ≤ 2*u) :
    (holes T y a H (afterTests u S+t)).card = D/a :=
  holes_card ha hp (columns_full hu ha P t ht) (outer_multiple (.inr (Nat.le_add_right _ _)))

private theorem misses_wall {t : ℕ} {c : Cell u} {j : Job u I}
    (live : (T).Active (wall c) t) (ne : j ≠ wall c)
    (lo : y j/a ≤ w c) (hi : w c < y j/a + (T).height j/a) : ¬(T).Active j t := by
  intro h
  have sep := scale_apart ha hp h live ne
  change Spacing.Separate (y j/a) ((T).height j/a) (w c) (a/a) at sep
  rw [Nat.div_self ha] at sep
  rcases sep with h|h <;> omega

variable [Fintype I]

theorem row_cover {c : Cell u} (occ : w c ∈ busy T y a c.1.val) :
    ∃ b : Block u, b.1 = c.1 ∧ w c ∈ Ico (x b) (x b+4) := by
  obtain ⟨j,hj,hlo,hhi⟩ := mem_busy.mp occ
  have neq : j ≠ wall c := by
    rintro rfl
    exact (Nat.lt_irrefl _) ((wall_active hu ha P c _).mp hj).1
  have live := (wall_active hu ha P c (c.1.val+1)).mpr
    ⟨Nat.lt_succ_self _,by unfold afterTests; omega⟩
  have absent := misses_wall hp live neq hlo hhi
  have e : (T).stop j = c.1.val+1 := by unfold Prefix.Active at *; omega
  obtain ⟨b,hb,rfl⟩ := stops_at_row e
  change w c < x b + 4*a/a at hhi
  rw [Nat.mul_div_cancel _ ha] at hhi
  exact ⟨b,hb,mem_Ico.mpr ⟨hlo,hhi⟩⟩

theorem col_cover {c : Cell u} (occ : w c ∈ busy T y a (afterTests u S+c.2.val+1))
    (ok : w c ∉ tips y a) :
    ∃ b : Long u, b.val.1 = c.2 ∧ w c ∈ Ico (z b) (z b+4) := by
  obtain ⟨j,hj,hlo,hhi⟩ := mem_busy.mp occ
  have neq : j ≠ wall c := by
    rintro rfl
    exact (Nat.not_succ_le_self _) ((wall_active hu ha P c _).mp hj).2
  have live := (wall_active hu ha P c (afterTests u S+c.2.val)).mpr
    ⟨by unfold afterTests; omega,le_rfl⟩
  have absent := misses_wall hp live neq hlo hhi
  have e : (T).start j = afterTests u S+c.2.val+1 := by unfold Prefix.Active at *; omega
  rcases starts_at_column e with ⟨b,hb,rfl⟩ | ⟨k,rfl⟩
  · change w c < z b + 4*a/a at hhi
    rw [Nat.mul_div_cancel _ ha] at hhi
    exact ⟨b,hb,mem_Ico.mpr ⟨hlo,hhi⟩⟩
  · change w c < y (edge k)/a + 2*a/a at hhi
    rw [Nat.mul_div_cancel _ ha] at hhi
    exact (ok (mem_biUnion.mpr ⟨k,mem_univ _,mem_Ico.mpr ⟨hlo,hhi⟩⟩)).elim

end DSA.Hardness.Grid.WallGeometry
