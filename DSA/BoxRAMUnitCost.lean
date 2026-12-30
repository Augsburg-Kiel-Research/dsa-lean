/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPrepare

@[expose] public section

/-!
# Charged preparation cost

The logarithmic factors below refer to the word cap W. Dependence
on the inherited-list length is at most quadratic. In particular
there is no quadratic term in the number of current jobs.
-/
namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

def unitCost (W : ℕ) := Strips.width W * Recover.logs W

theorem unit_le (W : ℕ) : Strips.width W ≤ unitCost W :=
  Nat.le_mul_of_pos_right _ (Recover.logs_pos _)

theorem unit_size (W : ℕ) : W.size+1 ≤ unitCost W := by
  apply le_trans _ (unit_le W)
  rw [Strips.width,nat_bits]
  omega

theorem unit_pos (W : ℕ) : 1 ≤ unitCost W :=
  (show 1 ≤ W.size+1 by omega).trans (unit_size W)

theorem find_bound (W x y : ℕ) :
    findCost W x y ≤ 400*unitCost W*(x+1)*(y+1) := by
  have hh := Marks.amount_le W x y
  have he := Nat.le_mul_of_pos_left ((x+1)*(y+1)) (unit_pos W)
  have hc : (discover.part (reg 1)).cost = 4 := by decide
  unfold findCost stagedCost callCost makeCost tabCost
  rw [hc]
  rw [Marks.scale,mul_assoc 256] at hh
  change Marks.amount W x y ≤ 256 * unitCost W * (x+1) * (y+1) at hh
  linarith [Nat.zero_le (x*y)]

theorem route_bound (W x y : ℕ) :
    routeCost W x y ≤ 200*unitCost W*(x+1)*(y+1) := by
  have hh := Nat.mul_le_mul_right ((x+1)*(y+1)) (unit_le W)
  have he := Nat.le_mul_of_pos_left ((x+1)*(y+1)) (unit_pos W)
  have hc : (routeTape.part (reg 1)).cost = 4 := by decide
  unfold routeCost stagedCost callCost makeCost tabCost Dispatch.amount
  rw [hc]
  linarith [Nat.zero_le (x*y),Nat.zero_le (Strips.width W*x),Nat.zero_le (Strips.width W*y),
    Nat.zero_le (Strips.width W*x*y)]

theorem unique_bound (W x : ℕ) :
    uniqueCost W x ≤ 80*unitCost W*(x+1) := by
  have hh := (sortCost_bound x W 1).trans (Nat.mul_le_mul_left _ (unit_size W))
  have he := Nat.le_mul_of_pos_left (x+1) (unit_pos W)
  unfold uniqueCost keepCost tabCost
  linarith

theorem assembly_bound (l r : ℕ → ℕ) (W : ℕ) (xs ys : List ℕ) :
    assemblyCost l r W xs ys ≤ 256*unitCost W*(ys.length+1)^2 := by
  let z := seed l r xs ys
  have h₀ : z.length ≤ 1+2*ys.length := seed_length _ _ _ _
  have h₁ := List.toFinset_card_le z
  have hc : (seedRecipe.part (reg 1)).cost = 3 := by decide
  have h₂ := Nat.pow_le_pow_left (show z.toFinset.card+1 ≤ 2*(ys.length+1) by omega) 2
  have h₃ := unique_bound W z.length
  have h₄ := Nat.mul_le_mul_left (80*unitCost W)
    (show z.length+1 ≤ 2*(ys.length+1)^2 by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) (ys.length+1)
      omega)
  have h₅ := Nat.le_mul_of_pos_left ((ys.length+1)^2) (unit_pos W)
  unfold assemblyCost
  change keepCost _ _+(makeCost _ z.length+(uniqueCost W z.length+priorityCost z.toFinset.card)) ≤ _
  unfold keepCost makeCost priorityCost tabCost
  rw [hc]
  linarith [Nat.zero_le (ys.length^2)]

theorem cost_bound (h : Recover.Ranked X l r) (W : ℕ) (xs ys : List ℕ) :
    cost X l r W xs ys ≤ 1100*unitCost W*(xs.length+1)*(ys.length+1)^2 := by
  have hh : ys.length+1 ≤ (ys.length+1)^2 := Nat.le_self_pow (by decide) _
  have h₁ := (find_bound W xs.length ys.length).trans (Nat.mul_le_mul_left _ hh)
  have h₂ := (assembly_bound l r W xs ys).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos xs.length))
  have h₃ := (route_bound W xs.length (marks X xs ys).length).trans
    (Nat.mul_le_mul_left _ (show (marks X xs ys).length+1 ≤ 2*(ys.length+1)^2 by
      have := marks_length h xs ys
      omega))
  unfold cost
  linarith [Nat.zero_le (unitCost W*(xs.length+1)*(ys.length+1)^2)]

end DSA.RAM.UnitHeap
