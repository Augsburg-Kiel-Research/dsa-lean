/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples

@[expose] public section

/-!
# Padding one coordinate of a triple list

Each new row uses a fresh value. Padding preserves a degree bound of
six and extends a double cover by taking each new row twice.
-/

namespace DSA.Hardness.Triples
open Finset

variable {R T : Type} {m q p : ℕ}
    (e : Fin m ≃ R ⊕ Fin p) (f : T ⊕ Fin p ≃ Fin q) (g : R → T)

/-- Reindex the old rows and the isolated padding rows. -/
def extend (i : Fin m) : Fin q := f (Sum.map g id (e i))

variable [Fintype R] [DecidableEq T]

private theorem extend_sum (w : R → ℕ) (k : ℕ) (x : Fin q) :
    (∑ i, if extend e f g i = x then Sum.elim w (fun _ => k) (e i) else 0) =
      Sum.elim (fun t => ∑ i, if g i = t then w i else 0) (fun _ => k) (f.symm x) := by
  calc
    _ = ∑ r : R ⊕ Fin p, if Sum.map g id r = f.symm x then
          Sum.elim w (fun _ => k) r else 0 := by
      apply Fintype.sum_equiv e
      intro i
      simp only [extend, ← Equiv.eq_symm_apply]
    _ = _ := by
      rw [Fintype.sum_sum_type]
      cases f.symm x <;> simp

theorem extend_degree (hg : ∀ t, (univ.filter (fun i => g i = t)).card ≤ 6) (x : Fin q) :
    (univ.filter (fun i => extend e f g i = x)).card ≤ 6 := by
  have h := extend_sum e f g (fun _ => 1) 1 x
  have one (r : R ⊕ Fin p) : Sum.elim (fun _ => 1) (fun _ => 1) r = 1 := by
    cases r <;> rfl
  simp only [one] at h
  rw [card_eq_sum_ones, sum_filter, h]
  cases f.symm x with
  | inl t =>
    simpa only [card_eq_sum_ones, sum_filter, Sum.elim_inl] using hg t
  | inr j => exact show (1 : ℕ) ≤ 6 by decide

theorem extend_cover (w : R → ℕ) (hw : ∀ t, (∑ i, if g i = t then w i else 0) = 2)
    (x : Fin q) :
    (∑ i, if extend e f g i = x then Sum.elim w (fun _ => 2) (e i) else 0) = 2 := by
  rw [extend_sum]
  cases f.symm x <;> simp [hw]

end DSA.Hardness.Triples
