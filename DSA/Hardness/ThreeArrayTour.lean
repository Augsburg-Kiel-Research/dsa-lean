/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeArrayLoad
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
## An Euler ordering of the square array

Traverse the rows in order once for each pair of columns. A block in
row r of traversal j has left column 2j + (r mod 2). Its right column
is the left column of the next block, including the wrap to the start.
Each cell occurs exactly once. Cutting the tour at column zero leaves
one half-block of that column at each outside end.
-/

namespace DSA.Hardness.Three.Array.Tour

variable {u : ℕ}

def index (b : Block u) := b.1.val + 2*u*b.2.val

theorem index_lt (b : Block u) : index b < 2*u^2 := by
  rw [show 2*u^2 = u*(2*u) by ring]
  exact (finProdFinEquiv (b.2,b.1)).isLt

theorem index_inj : Function.Injective (index (u:=u)) := by
  intro b c e
  have p : finProdFinEquiv (b.2,b.1) = finProdFinEquiv (c.2,c.1) := Fin.ext e
  exact congrArg Prod.swap (finProdFinEquiv.injective p)

def cycle (i : Fin u) : Fin u :=
  if h : i.val+1 < u then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

def back (i : Fin u) : Fin u :=
  if h : 0 < i.val then ⟨i.val-1,by omega⟩ else ⟨u-1,by omega⟩

theorem back_cycle (i : Fin u) : back (cycle i) = i := by
  apply Fin.ext
  unfold cycle
  split <;> simp [back]
  omega

theorem cycle_inj : Function.Injective (cycle (u:=u)) :=
  (show Function.LeftInverse back (cycle (u:=u)) from back_cycle).injective

def next (b : Block u) : Block u :=
  if h : b.1.val+1 < 2*u then (⟨b.1.val+1,h⟩,b.2) else (⟨0,by omega⟩,cycle b.2)

theorem index_next (b : Block u) :
    index (next b) = index b+1 ∨ index b+1 = 2*u^2 ∧ index (next b) = 0 := by
  unfold next
  split
  · left
    simp only [index]
    omega
  · have row : b.1.val+1 = 2*u := by omega
    unfold cycle
    split
    · left
      simp only [index, Nat.mul_succ]
      omega
    · right
      have slot : b.2.val+1 = u := by omega
      have e : 2*u*b.2.val+2*u = 2*u^2 := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, slot]; ring
      simp only [index, Nat.mul_zero, add_zero, and_true]
      omega

def col (b : Block u) : Row u := ⟨2*b.2.val + b.1.val%2, by omega⟩

theorem col_parity (b : Block u) : (col b).val % 2 = b.1.val%2 := by
  simp [col]

theorem next_parity (b : Block u) : (col (next b)).val % 2 = 1 - b.1.val%2 := by
  rw [col_parity]
  unfold next
  split <;> simp only <;> omega

def visit (p : Block u × Bool) : Cell u :=
  (p.1.1, if p.2 then col (next p.1) else col p.1)

def pairNum (c : Row u) : Fin u := ⟨c.val / 2, by omega⟩

theorem pair_col (b : Block u) : pairNum (col b) = b.2 := by
  apply Fin.ext
  simp only [pairNum,col]
  omega

/-- Recover the visit from the row and column. The parities determine
the side. A right visit in the last row reaches the next column pair. -/
def unvisit (c : Cell u) : Block u × Bool :=
  if c.2.val % 2 = c.1.val % 2 then ((c.1,pairNum c.2),false)
  else ((c.1,if c.1.val+1 < 2*u then pairNum c.2 else back (pairNum c.2)),true)

theorem unvisit_visit : Function.LeftInverse (unvisit (u:=u)) visit := by
  rintro ⟨⟨r,i⟩,s⟩
  cases s
  · simp [unvisit,visit,col_parity,pair_col]
  · have diff : (col (next (r,i))).val % 2 ≠ r.val % 2 := by
      rw [next_parity]
      dsimp only
      omega
    simp only [visit,ite_true,unvisit,pair_col,diff,ite_false]
    by_cases h : r.val+1 < 2*u
    · simp [next,h]
    · simp [next,h,back_cycle]

theorem visit_inj : Function.Injective (visit (u:=u)) := unvisit_visit.injective

def tour (u : ℕ) : Block u × Bool ≃ Cell u where
  toFun := visit
  invFun := unvisit
  left_inv := unvisit_visit
  right_inv := by
    have bij := (Fintype.bijective_iff_injective_and_card (visit (u:=u))).mpr
      ⟨visit_inj, by rw [Fintype.card_prod,block_card,cell_card,Fintype.card_bool,Nat.mul_comm]⟩
    intro c
    obtain ⟨p,rfl⟩ := bij.surjective c
    rw [unvisit_visit p]

def block (c : Cell u) := ((tour u).symm c).1
def right (c : Cell u) := ((tour u).symm c).2
def half (c : Cell u) := 2*index (block c) + if right c then 1 else 0

theorem visit_cell (c : Cell u) : visit (block c,right c) = c :=
  (tour u).apply_symm_apply c

theorem row (c : Cell u) : (block c).1 = c.1 := congrArg Prod.fst (visit_cell c)

theorem column (c : Cell u) :
    (if right c then col (next (block c)) else col (block c)) = c.2 :=
  congrArg Prod.snd (visit_cell c)

theorem half_lt (c : Cell u) : half c < 2*(2*u^2) := by
  have := index_lt (block c)
  unfold half
  split <;> omega

theorem half_inj : Function.Injective (half (u:=u)) := by
  intro c d h
  unfold half at h
  have e : index (block c) = index (block d) := by split_ifs at h <;> omega
  have s : right c = right d := by
    rw [e] at h
    cases hc : right c <;> cases hd : right d <;> simp_all
  exact (visit_cell c).symm.trans ((congrArg visit (Prod.ext (index_inj e) s)).trans (visit_cell d))

/-- The first coordinate of the final block is its column and the
second indexes the visits to this column. -/
def pivot (b : Block u) : Block u :=
  (⟨2*b.2.val+b.1.val%2, by omega⟩, ⟨b.1.val/2, by omega⟩)

theorem pivot_col (b : Block u) : col (pivot b) = b.1 := by
  apply Fin.ext
  simp only [col,pivot]
  omega

theorem pivot_inj : Function.Injective (pivot (u:=u)) := by
  intro b c h
  have fst := (pivot_col b).symm.trans ((congrArg col h).trans (pivot_col c))
  have snd := congrArg (fun p : Block u => p.1.val) h
  simp only [pivot] at snd
  exact Prod.ext fst (Fin.ext (by omega))

def boundary (b : Long u) := index (pivot b.val)

theorem boundary_pos (b : Long u) : 0 < boundary b := by
  have hu : 0 < u := Nat.zero_lt_of_lt b.val.2.isLt
  have zero : index (pivot (corner hu)) = 0 := by simp [index,pivot,corner]
  by_contra! h
  have e := pivot_inj (index_inj ((Nat.eq_zero_of_le_zero h).trans zero.symm))
  exact (Finset.mem_erase.mp ((noncorner hu _).mpr b.property)).1 e

theorem boundary_inj : Function.Injective (boundary (u:=u)) :=
  fun _ _ e => Subtype.ext (pivot_inj (index_inj e))

theorem boundary_lt (b : Long u) : boundary b < 2*u^2 := index_lt _

theorem touches (c : Cell u) (b : Long u)
    (lo : 2*boundary b ≤ half c+1) (hi : half c ≤ 2*boundary b) :
    c.2 = b.val.1 := by
  have eq := column c
  have pos := boundary_pos b
  unfold half at lo hi
  split at eq
  · rename_i h
    rw [ite_eq_left h] at lo hi
    have e : index (next (block c)) = boundary b := by
      have := index_next (block c)
      have := boundary_lt b
      omega
    exact eq.symm.trans ((congrArg col (index_inj e)).trans (pivot_col _))
  · rename_i h
    rw [ite_eq_right h] at lo hi
    have e : index (block c) = boundary b := by omega
    exact eq.symm.trans ((congrArg col (index_inj e)).trans (pivot_col _))

theorem outside (c : Cell u) (endpt : half c = 0 ∨ half c+1 = 2*(2*u^2)) :
    c.2.val = 0 := by
  have hu : 0 < u := Nat.zero_lt_of_lt (block c).2.isLt
  have zero (b : Block u) (h : index b = 0) : (col b).val = 0 := by
    have eq := index_inj (show index b = index (corner hu) by
      rw [h]; simp [corner,index])
    simp [eq,corner,col]
  have eq := column c
  unfold half at endpt
  split at eq
  · rename_i h
    rw [ite_eq_left h] at endpt
    have := index_next (block c)
    have := index_lt (next (block c))
    rw [← eq]
    exact zero _ (by omega)
  · rename_i h
    rw [ite_eq_right h] at endpt
    rw [← eq]
    exact zero _ (by omega)

end DSA.Hardness.Three.Array.Tour
