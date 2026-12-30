/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactSides

@[expose] public section

/-!
# Overflow accounting at a slot
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {p : Params} {X : Instance ι} {y : ι → ℝ} {H : ℝ}

omit [Fintype ι] in
theorem mass_union (A B : Finset ι) : total X (A ∪ B) ≤ total X A + total X B := by
  have he : total X (A ∪ B) + total X (A ∩ B) = total X A + total X B :=
    sum_union_inter
  exact (le_add_of_nonneg_right (X.mass_nonneg _)).trans_eq he

omit [Fintype ι] in
theorem mass_cells {γ : Type} (A : Finset γ) (L : γ → Finset ι) {U : ℝ}
    (h : ∀ b, total X (L b) ≤ U) : total X (A.biUnion L) ≤ A.card * U := by
  induction A using Finset.induction_on with
  | empty => simp [total]
  | @insert b A hn ih =>
    have he : (insert b A).biUnion L = A.biUnion L ∪ L b := by ext; simp [or_comm]
    rw [he,card_insert_of_notMem hn,Nat.cast_succ,add_mul,one_mul]
    exact (mass_union _ _).trans (add_le_add ih (h b))

theorem lost (hy : X.Fits y H) {m : Finset ι} (h : ∀ t, charge p X m t ≤ p.a)
    (t : ℚ) : total X (active X (small p X \ keep p X y m) t) ≤ p.a := by
  apply le_trans _ (h t)
  apply (X.mass_mono (lost_in p y m t)).trans
  apply (mass_union _ _).trans
  apply add_le_add (le_add_of_nonneg_right (X.mass_nonneg _))
  apply (mass_cells _ _ (fun b => cell_load p hy (Subset.refl (small p X)) b t)).trans
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (used_size p X y m t)) (positive p).le
  push_cast at hh
  linarith

end
end DSA.Batch.Contact
