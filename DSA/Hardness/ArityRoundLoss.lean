/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityPotential
public import DSA.Hardness.ArityPhaseLoss
public import DSA.Hardness.ArityTerminalTested

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

variable {ι : Type} [Fintype ι] {H r a D : ℕ} {B : Grid.Band ι H}

private theorem sub_cells {A C : Finset ℕ} {w : ℕ} (h : A ⊆ C) (hw : 0 < w) :
    A ⊆ cells C w := fun x hx => mem_cells.mpr ⟨x,h hx,le_rfl,by omega⟩

private theorem combine {x y s t m z d k : ℕ} (hr : 7 ≤ r)
    (one : (s+k*x)*a ≤ m*a + r*(6*budget (6*(x-s)) D a+18*D))
    (two : (m+k*y)*a ≤ t*a + r*(6*budget (6*(x-s)) D a+18*D))
    (upper : z ≤ k*x + x + k*y)
    (old : x-s ≤ d) :
    2*(z-t)*a ≤ 240*r*(d*a+D) := by
  let L := (x-s)*a
  have bal : (z-t)*a ≤ L+2*(r*(6*budget (6*(x-s)) D a+18*D)) := by
    have le := Nat.mul_le_mul_right a upper
    rw [Nat.add_mul] at one two
    rw [Nat.add_mul, Nat.add_mul] at le
    unfold L
    rw [Nat.sub_mul,Nat.sub_mul]
    omega
  have high : L ≤ d*a := Nat.mul_le_mul_right a old
  have sm : L ≤ r*(d*a) := high.trans (Nat.le_mul_of_pos_left _ (by omega))
  have b : budget (6*(x-s)) D a = 6*L+7*D := by rw [budget,Nat.mul_assoc]
  rw [b] at bal
  rw [Nat.mul_assoc]
  calc
    _ ≤ 2*(r*(d*a)+2*(r*(6*(6*(d*a)+7*D)+18*D))) :=
      Nat.mul_le_mul_left 2 (bal.trans (Nat.add_le_add sm
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (by omega)))))
    _ = 146*(r*(d*a)) + 240*(r*D) := by ring
    _ ≤ 240*r*(d*a+D) := by rw [Nat.mul_add,Nat.mul_assoc 240,Nat.mul_assoc 240]; omega

/-- The projections charge a missing child or an extra head locally.
There are exactly r head contributions per color counting both ends
of each iteration and the initial transition. -/
theorem round_loss (hr : 7 ≤ r ∧ r%2 = 1) (ha : 0 < a) (U : Round B r a D) :
    loss B (U.finals true) (U.finals false)*a ≤ 240*r*(loss B U.red U.blue*a + D) := by
  obtain ⟨l,h,l',h',T,T',h₁,h₂,m₁,m₂⟩ := U.tested hr ha
  have pos : 0 < 21*(r*a) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) ha)
  have first := Phase.phase_points true hr ha h₁ (empty_subset _) (sub_cells Subset.rfl pos) m₁
  rw [empty_union, empty_union] at first
  have s₁ : U.first.output false ⊆ U.middle := by
    rw [U.middle_eq]
    exact sub_cells subset_union_right (by omega)
  have s₂ : U.first.output true ⊆ U.middle := by
    rw [U.middle_eq]
    exact sub_cells subset_union_left (by omega)
  have second := Phase.phase_points false hr ha h₂ s₁ s₂ m₂
  rw [union_comm (U.first.output false) U.blue] at second
  have high : (U.finals true).card ≤
      (iters r+1)*U.red.card + U.red.card + (iters r+1)*U.blue.card :=
    (card_union_le _ _).trans (Nat.add_le_add (U.first.output_le true) (U.second.output_le false))
  have old : U.red.card - totalScore B U.red U.blue ≤ loss B U.red U.blue := by
    unfold loss
    split <;> omega
  have new : loss B (U.finals true) (U.finals false) ≤
      2*((U.finals true).card-totalScore B (U.finals true) (U.finals false)) := by
    unfold loss
    split <;> omega
  apply (Nat.mul_le_mul_right _ new).trans
  exact combine (m := totalScore B (U.first.output true) (U.blue ∪ U.first.output false))
    (s := totalScore B U.red U.blue) hr.1 first second high old


end DSA.Hardness.Arity
