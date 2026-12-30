/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawTests

@[expose] public section

/-!
# Simultaneous fixing over all copies and periods

Before fixing the draws at a depth the tests may use the complete
choices of all earlier depths. Each row reads its own period's draw.
-/

namespace DSA.Parameters.Trial
open Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {d : ℕ} {V : Node ι}

abbrev Panels (ι : Type) (D : ℕ) := Coins ι D → ℕ → Node ι → ℤ → Finset (Score D)

def Before (d : ℕ) (z z' : Coins ι D) := ∀ i < d, z i = z' i

def FixedAt (T : Trial X D H) (C : Panels ι D) (z : Coins ι D) (d : ℕ) :=
  ∀ V ∈ T.copies d, ∀ u ∈ T.units d V, ∀ f ∈ C z d V u,
    (∑ r, f r (z d V r (T.unitPeriod d V u r))) ≤
      (∑ r, mean (f r)) + 1 / (base D : ℚ)^120

structure AdmissibleTests (T : Trial X D H) (C : Panels ι D) : Prop where
  prior : ∀ d z z', Before d z z' → C z d = C z' d
  bounds : ∀ z d, d < stages D → ∀ V ∈ T.copies d, Bounded (C z d V) (T.units d V)

variable {C : Panels ι D} {z z' : Coins ι D}

theorem fix_depth (h : T.AdmissibleTests C) (z : Coins ι D) (hd : d < stages D) :
    ∃ z', Before d z z' ∧ T.FixedAt C z' d := by
  classical
  have one (V : Node ι) : ∃ f : RowId D → Finset ℚ → Raw D,
      V ∈ T.copies d → ∀ u ∈ T.units d V, ∀ g ∈ C z d V u,
        (∑ r, g r (f r (T.unitPeriod d V u r))) ≤
          (∑ r, mean (g r)) + 1 / (base D : ℚ)^120 := by
    by_cases hv : V ∈ T.copies d
    · obtain ⟨f,hf⟩ := fix_copy (h.bounds z d hd V hv)
      exact ⟨f,fun _ => hf⟩
    exact ⟨z d V,fun he => (hv he).elim⟩
  choose f hf using one
  let z' := Function.update z d f
  have he : Before d z z' := fun i hi => (Function.update_of_ne hi.ne f z).symm
  refine ⟨z',he,?_⟩
  rw [FixedAt,← h.prior _ _ _ he,show z' d = f from Function.update_self ..]
  exact hf

theorem fix_tree (h : T.AdmissibleTests C) : ∃ z, ∀ d < stages D, T.FixedAt C z d := by
  have aux (n : ℕ) (hn : n ≤ stages D) : ∃ z, ∀ d < n, T.FixedAt C z d := by
    induction n with
    | zero => exact ⟨fun _ _ _ _ => ⟨0,Draw.samples_pos _⟩,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      obtain ⟨z',he,hf⟩ := fix_depth h z (d := n) hn
      refine ⟨z',fun d hd => ?_⟩
      rcases (Nat.le_of_lt_succ hd).eq_or_lt with rfl | hl
      · exact hf
      have hh : Before d z z' := fun i hi => he i (hi.trans hl)
      rw [FixedAt,← h.prior _ _ _ hh,← he d hl]
      exact hz d hl
  exact aux _ le_rfl

end DSA.Parameters.Trial
