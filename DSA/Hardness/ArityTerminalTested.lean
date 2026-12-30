/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTerminalJoin
public import DSA.Hardness.ArityTimeRound

@[expose] public section

/-!
# Windows tested in both phases of an odd-arity round

For the second phase both colors of children from the first phase
are separators. The number of their runs against the original blue
parents is at least the number of tested first-phase windows.
-/

namespace DSA.Hardness.Arity.Round
open Finset Phase

variable {ι : Type} [Fintype ι] {H r a D : ℕ} {B : Grid.Band ι H}
  (U : Round B r a D)

private theorem red_est (R C : Finset ℕ) :
    2*totalScore B R C ≤ R.card + ∑ i, (singles B i R C).card := by
  rw [totalScore_eq,mul_sum]
  have h := sum_le_sum (s := univ) (fun i _ =>
    solo_count (box B i ∩ R) (box B i ∩ C))
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_right (box_budget B R) _)

private theorem blue_est {R C : Finset ℕ} (h : Disjoint C R) :
    2*totalScore B C R ≤ R.card + (∑ i, (singles B i R C).card) + 2*Fintype.card ι := by
  have one (i : ι) :
      2*score (box B i ∩ C) (box B i ∩ R) ≤
        (box B i ∩ R).card + (singles B i R C).card + 2 := by
    have d : Disjoint (box B i ∩ C) (box B i ∩ R) :=
      h.mono inter_subset_right inter_subset_right
    exact (innerSolo_count d).trans (Nat.add_le_add_right
      (Nat.add_le_add_left (card_filter_le _ _) _) _)
  rw [totalScore_eq,mul_sum]
  have sum := sum_le_sum (s := univ) (fun i _ => one i)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,
    Nat.mul_comm (Fintype.card ι)] at sum
  exact sum.trans (Nat.add_le_add_right (Nat.add_le_add_right (box_budget B R) _) _)

private theorem loss {m n t v s z k : ℕ}
    (balance : n+k ≤ m)
    (red : 2*s*a ≤ m*a+t*a+2*D)
    (blue : 2*z*a ≤ n*a+v*a+2*k*a+2*D) (mid : t ≤ z) :
    m*a ≤ t*a + (6*(m-s))*a + 6*D ∧ n*a ≤ v*a + (6*(m-s))*a + 6*D := by
  have bal := Nat.mul_le_mul_right a balance
  have tz := Nat.mul_le_mul_right a mid
  rw [Nat.add_mul] at bal
  rw [Nat.mul_assoc 2] at red
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2] at blue
  rw [Nat.mul_assoc 6,Nat.sub_mul]
  omega

theorem tested (hr : 7 ≤ r ∧ r%2=1) (ha : 0 < a) :
    ∃ (l₁ h₁ l₂ h₂ : ℕ → ℕ) (T₁ T₂ : Finset ℕ),
      U.first.Tight l₁ h₁ T₁ ∧ U.second.Tight l₂ h₂ T₂ ∧
      U.red.card*a ≤ T₁.card*a + (6*(U.red.card-totalScore B U.red U.blue))*a + 6*D ∧
      U.blue.card*a ≤ T₂.card*a + (6*(U.red.card-totalScore B U.red U.blue))*a + 6*D := by
  have pos : 0 < 21*(r*a) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) ha)
  let C := U.first.output true ∪ U.first.output false
  have cut (i : ι) (x : ℕ) (hx : x ∈ C) : (B.c i).cut x (21*a) := by
    obtain ⟨p,hp⟩ := U.first.mem_outputs.mp hx
    rw [← end_size p]
    exact U.first.cut i p.val x hp
  have ds : Disjoint C U.blue := by
    refine disjoint_left.mpr ?_
    intro z hz hb
    apply U.second.old_free z hb z (mem_Ico.mpr (by omega))
    rw [U.middle_eq]
    exact mem_union_right _ (mem_cells.mpr ⟨z,hz,by omega⟩)
  obtain ⟨l₁,h₁,T₁,ok₁,le₁,mid⟩ := U.first.tested (by omega) ha pos rfl U.second.old_cut
  obtain ⟨l₂,h₂,T₂,ok₂,le₂,_⟩ :=
    U.second.tested (by omega) ha (by omega : 0 < 21*a) U.middle_eq cut
  have red := Nat.mul_le_mul_right a (red_est (B := B) U.red U.blue)
  have blue := Nat.mul_le_mul_right a (blue_est (B := B) ds)
  rw [Nat.add_mul] at red
  rw [Nat.add_mul,Nat.add_mul] at blue
  refine ⟨l₁,h₁,l₂,h₂,T₁,T₂,ok₁,ok₂,?_⟩
  apply loss (z := totalScore B C U.blue) U.balance _ _ mid
  · omega
  · change (∑ i, (singles B i U.blue C).card)*a ≤ T₂.card*a + 2*D at le₂
    omega

end DSA.Hardness.Arity.Round
