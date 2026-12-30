/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ReportTimeCycle
public import DSA.Hardness.Canonical

@[expose] public section

/-!
# Reading a coordinate from a flattened formula

A table of n literal positions gives 2n cycle rows, n first completions,
4n free completions, then the padding rows. The arithmetic below follows
the sum and product bijections of the numbered triple construction.
-/

namespace DSA.Hardness.Wire
open Triples

def bit (b : Bool) : ℕ := if b then 1 else 0

def cycleEntry (t : FormulaTable) (g x : ℕ) :=
  if g = 0 then x else
  if g = 1 then x / 2 else
  if x % 2 = 1 then nextPosition t (x / 2) else x / 2

def firstEntry (t : FormulaTable) (g k : ℕ) :=
  if g = 0 then 2*k + bit (!(t.getD k (0,false)).2) else t.length + k / 3

def freeEntry (n g y : ℕ) :=
  if g = 0 then 2*(y/4) + y%2 else n + n/3 + 2*(y/12) + y/2%2

def coordinate (t : FormulaTable) (g x : ℕ) : ℕ :=
  let n := t.length
  if x < 2*n then cycleEntry t g x else
  if x < 3*n then firstEntry t g (x - 2*n) else
  if x < 7*n then freeEntry n g (x - 3*n) else
  2*n + (x - 7*n)

variable {M V : ℕ} {F : Formula M V} {t : FormulaTable}

private theorem pickX (p : ℕ) (F : Formula M V) (w : Row M ⊕ Fin p) :
    (values p F 0 ((index p).symm w)).val = (token p (Sum.map (X F) id w)).val := by
  simp [values, extend]

private theorem pickY (p : ℕ) (F : Formula M V) (w : Row M ⊕ Fin p) :
    (values p F 1 ((index p).symm w)).val = (slot p (Sum.map Y id w)).val := by
  simp [values, extend]

private theorem pickZ (p : ℕ) (F : Formula M V) (w : Row M ⊕ Fin p) :
    (values p F 2 ((index p).symm w)).val =
      (slot p (Sum.map (Z F (cycle F)) id w)).val := by
  simp [values, extend]

private theorem tokenValue (p : ℕ) (i : Occ M) (b : Bool) :
    (token p (.inl (i,b))).val = bit b + 2*(finProdFinEquiv i).val := by
  cases b <;> rfl

private theorem slotCycle (p : ℕ) (i : Occ M) :
    (slot p (.inl (.inl i))).val = (finProdFinEquiv i).val := rfl

private theorem slotFirst (p : ℕ) (i : Fin M) :
    (slot p (.inl (.inr (.inl i)))).val = M*3 + i.val := rfl

private theorem slotFree (p : ℕ) (i : Fin M) (b : Bool) :
    (slot p (.inl (.inr (.inr (i,b))))).val = M*3 + (M + (bit b + 2*i.val)) := by
  cases b <;> rfl

private theorem coord3 (g : Fin 3) : g = 0 ∨ g = 1 ∨ g = 2 := by omega

namespace Represents
variable (h : Represents t F) (p : ℕ) (g : Fin 3)
include h

private theorem cycle_entry (i : Occ M) (b : Bool) :
    let x := (index p).symm (.inl (.inl (i,b)))
    coordinate t g.val x.val = (values p F g x).val := by
  dsimp only
  have num : ((index p).symm (.inl (.inl (i,b)))).val =
      bit b + 2*(finProdFinEquiv i).val := by cases b <;> rfl
  have hb : bit b ≤ 1 := by cases b <;> decide
  have hk := (finProdFinEquiv i).isLt
  have div : (bit b + 2*(finProdFinEquiv i).val)/2 = (finProdFinEquiv i).val := by omega
  have rem : (bit b + 2*(finProdFinEquiv i).val)%2 = bit b := by omega
  simp only [coordinate,num,h.length,ite_eq_left (show bit b + 2*(finProdFinEquiv i).val <
      2*(M*3) by omega)]
  rcases coord3 g with rfl | rfl | rfl
  · rw [pickX,Sum.map_inl,X,tokenValue]
    rfl
  · rw [pickY,Sum.map_inl,Y,slotCycle]
    exact div
  · rw [pickZ,Sum.map_inl,Z,slotCycle]
    change (if (bit b + 2*(finProdFinEquiv i).val)%2 = 1 then
        nextPosition t ((bit b + 2*(finProdFinEquiv i).val)/2)
        else (bit b + 2*(finProdFinEquiv i).val)/2) = _
    rw [rem, div, h.next_eq]
    cases b <;> rfl

private theorem first_entry (i : Occ M) :
    let x := (index p).symm (.inl (.inr (.inl i)))
    coordinate t g.val x.val = (values p F g x).val := by
  dsimp only
  have num : ((index p).symm (.inl (.inr (.inl i)))).val =
      M*3*2 + (finProdFinEquiv i).val := rfl
  have hk := (finProdFinEquiv i).isLt
  have form : (finProdFinEquiv i).val = i.2.val + 3*i.1.val := rfl
  simp only [coordinate,num,h.length,ite_eq_right (show ¬ M*3*2 + (finProdFinEquiv i).val <
      2*(M*3) by omega), ite_eq_left (show M*3*2 + (finProdFinEquiv i).val < 3*(M*3) by omega),
      show M*3*2 + (finProdFinEquiv i).val - 2*(M*3) = (finProdFinEquiv i).val by omega]
  rcases coord3 g with rfl | rfl | rfl <;>
    simp only [pickX,pickY,pickZ,Sum.map_inl,X,Y,Z,tokenValue,slotFirst,firstEntry,
      h.entry,h.length] <;> split_ifs <;> omega

private theorem free_entry (i : Occ M) (j b : Bool) :
    let x := (index p).symm (.inl (.inr (.inr (i,j,b))))
    coordinate t g.val x.val = (values p F g x).val := by
  dsimp only
  let y := bit b + 2*bit j + 4*(finProdFinEquiv i).val
  have num : ((index p).symm (.inl (.inr (.inr (i,j,b))))).val =
      M*3*2 + (M*3 + y) := by cases b <;> cases j <;> rfl
  have hk := (finProdFinEquiv i).isLt
  have form : (finProdFinEquiv i).val = i.2.val + 3*i.1.val := rfl
  have hb : bit b ≤ 1 := by cases b <;> decide
  have hj : bit j ≤ 1 := by cases j <;> decide
  simp only [coordinate,num,h.length,ite_eq_right (show ¬ M*3*2 + (M*3 + y) < 2*(M*3) by omega),
    ite_eq_right (show ¬ M*3*2 + (M*3 + y) < 3*(M*3) by omega),
    ite_eq_left (show M*3*2 + (M*3 + y) < 7*(M*3) by omega),
    show M*3*2 + (M*3 + y) - 3*(M*3) = y by omega]
  rcases coord3 g with rfl | rfl | rfl <;>
    simp only [pickX,pickY,pickZ,Sum.map_inl,X,Y,Z,tokenValue,slotFree,freeEntry] <;>
    split_ifs <;> omega

private theorem extra_entry (i : Fin p) :
    let x := (index (M := M) p).symm (.inr i)
    coordinate t g.val x.val = (values p F g x).val := by
  dsimp only
  have num : ((index (M := M) p).symm (.inr i)).val = 21*M + i.val := rfl
  have tk : (token (M := M) p (.inr i)).val = 6*M + i.val := rfl
  have sl : (slot (M := M) p (.inr i)).val = 6*M + i.val := rfl
  rcases coord3 g with rfl | rfl | rfl <;>
    simp only [pickX,pickY,pickZ,Sum.map_inr,id_eq,tk,sl,coordinate,num,h.length] <;>
    split_ifs <;> omega

theorem coordinate_eq (x : Fin (21*M+p)) :
    coordinate t g.val x.val = (values p F g x).val := by
  obtain ⟨w,rfl⟩ := (index p).symm.surjective x
  rcases w with (⟨i,b⟩ | i | ⟨i,j,b⟩) | u
  · exact h.cycle_entry p g i b
  · exact h.first_entry p g i
  · exact h.free_entry p g i j b
  · exact h.extra_entry p g u

end Represents
end DSA.Hardness.Wire
