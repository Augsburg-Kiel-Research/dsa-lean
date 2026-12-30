/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ReportTime

@[expose] public section

/-!
# Computing the multiplicity of a numbered row

Each cycle row is used once. At the first two positions a first
completion and a free completion select opposite signs. At the third
position the two signs are selected by two free completions. A padding
row is the only row for its new token and so is used twice.
-/

namespace DSA.Hardness.Wire
open Triples

def freeWeight (u : FormulaTable) (j : ℕ) :=
  if j/2%2 = 1 then
    if j/4%3 = 2 then 1 else 0
  else
    if j/4%3 = 2 then 0 else
    if j%2 = bit (u.getD (j/4) (0,false)).2 then 1 else 0

def weights (extra : ℕ) (u : FormulaTable) (i : ℕ) : ℕ :=
  let n := u.length
  if i < 2*n then 1 else
  if i < 3*n then (if (i-2*n)%3 = 2 then 0 else 1) else
  if i < 7*n then freeWeight u (i-3*n) else
  if i < 7*n+extra then 2 else 0

theorem weights_le (extra : ℕ) (u : FormulaTable) (i : ℕ) :
    weights extra u i ≤ 2 := by
  simp only [weights,freeWeight]
  split_ifs <;> decide

namespace Represents

variable {M V : ℕ} {u : FormulaTable} {F : Formula M V} (h : Represents u F) (p : ℕ)
include h

private theorem w_cycle (i : Occ M) (b : Bool) :
    weights p u ((index p).symm (.inl (.inl (i,b)))).val = 1 := by
  have num : ((index p).symm (.inl (.inl (i,b)))).val =
      bit b + 2*(finProdFinEquiv i).val := by cases b <;> rfl
  have hb : bit b ≤ 1 := by cases b <;> decide
  have hk := (finProdFinEquiv i).isLt
  simp only [weights,num,h.length,ite_eq_left (show bit b + 2*(finProdFinEquiv i).val <
      2*(M*3) by omega)]

private theorem w_first (i : Occ M) :
    weights p u ((index p).symm (.inl (.inr (.inl i)))).val =
      if i.2 = 2 then 0 else 1 := by
  have num : ((index p).symm (.inl (.inr (.inl i)))).val =
      M*3*2 + (finProdFinEquiv i).val := rfl
  have hk := (finProdFinEquiv i).isLt
  have form : (finProdFinEquiv i).val = i.2.val + 3*i.1.val := rfl
  simp only [weights,num,h.length]
  split_ifs <;> omega

private theorem w_free (i : Occ M) (j b : Bool) :
    weights p u ((index p).symm (.inl (.inr (.inr (i,j,b))))).val =
      coverWeight F (free i j b) := by
  let y := bit b + 2*bit j + 4*(finProdFinEquiv i).val
  have num : ((index p).symm (.inl (.inr (.inr (i,j,b))))).val =
      M*3*2 + (M*3 + y) := by cases b <;> cases j <;> rfl
  have hk := (finProdFinEquiv i).isLt
  have form : (finProdFinEquiv i).val = i.2.val + 3*i.1.val := rfl
  have hb : bit b ≤ 1 := by cases b <;> decide
  have hj : bit j ≤ 1 := by cases j <;> decide
  simp only [weights,num,h.length,ite_eq_right (show ¬ M*3*2 + (M*3 + y) < 2*(M*3) by omega),
    ite_eq_right (show ¬ M*3*2 + (M*3 + y) < 3*(M*3) by omega),
    ite_eq_left (show M*3*2 + (M*3 + y) < 7*(M*3) by omega),
    show M*3*2 + (M*3 + y) - 3*(M*3) = y by omega]
  have two : y/2%2 = bit j := by omega
  have fourth : y/4 = (finProdFinEquiv i).val := by omega
  have last : y%2 = bit b := by omega
  have pos : (finProdFinEquiv i).val % 3 = i.2.val := by omega
  have final : i.2.val = 2 ↔ i.2 = 2 := by omega
  simp only [freeWeight,two,fourth,last,h.entry,pos,final]
  cases j <;> cases b <;> cases hw : F.want i <;>
    simp [bit,free,coverWeight,hw]

private theorem w_extra (i : Fin p) :
    weights p u ((index (M := M) p).symm (.inr i)).val = 2 := by
  have num : ((index (M := M) p).symm (.inr i)).val = 21*M + i.val := rfl
  simp only [weights,num,h.length]
  split_ifs <;> omega

theorem weights_eq (i : Fin (21*M+p)) :
    weights p u i.val = Sum.elim (coverWeight F) (fun _ => 2) (index p i) := by
  obtain ⟨w,rfl⟩ := (index p).symm.surjective i
  rw [Equiv.apply_symm_apply]
  rcases w with (⟨i,b⟩ | i | ⟨i,j,b⟩) | k
  · exact h.w_cycle p i b
  · exact h.w_first p i
  · exact h.w_free p i j b
  · exact h.w_extra p k

theorem weights :
    let w := fun i : Fin (21*M+p) => Wire.weights p u i.val
    (∀ i, w i ≤ 2) ∧ (∀ g x, (∑ i, if values p F g i = x then w i else 0) = 2) := by
  refine ⟨fun i => weights_le p u i.val,?_⟩
  intro g x
  obtain ⟨_,hx,hy,hz⟩ := coverWeight_spec F (cycle F)
  simp only [h.weights_eq]
  unfold values
  split
  · exact extend_cover _ (token p) _ _ hx x
  split
  · exact extend_cover _ (slot p) _ _ hy x
  · exact extend_cover _ (slot p) _ _ hz x

end Represents
end DSA.Hardness.Wire
