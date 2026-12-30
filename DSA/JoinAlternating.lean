/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRetain
public import DSA.JoinRank

@[expose] public section

/-!
# Alternating rows

Theorem altjoin. Start with an arbitrary integral layout of the split
instance, mark exactly the odd heights outside the pairs, and compute
p by longest-path shifts. The rank uses the actual shifted addresses.
All intersecting pairs participate in the orientation, regardless of
their lifetime classes. No queue restriction is needed.
-/

namespace DSA.Join.Rows

variable {ι π τ : Type}
variable {Y : Instance (Together ι π τ)} {d z : Apart ι π τ → ℕ}
variable {H u : ℕ}

def marks (d : Apart ι π τ → ℕ) : Apart ι π τ → ℕ :=
  Sum.elim (fun i => d (.inl i) % 2)
    (Sum.elim (fun _ => 0) (fun i => d (.inr (.inr i)) % 2))

theorem marks_le (d : Apart ι π τ → ℕ) : ∀ i, marks d i ≤ d i := by
  rintro (i|i|i) <;> simp [marks,Nat.mod_le]

theorem marks_small (d : Apart ι π τ → ℕ) (i) : marks d i ≤ 1 := by
  rcases i with i|i|i <;> simp [marks] <;> omega

theorem rounded (hd : (cut Y).Integral d) : Rounded Y (d + marks d) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [hd,Pi.add_apply]
    exact ⟨Nat.cast_le.mpr (Nat.le_add_right _ _),by simp [marks]; omega⟩
  · have hh := hd (.inr (.inl i))
    change (1:ℚ) = d (.inr (.inl i)) at hh
    simpa [marks] using (show d (.inr (.inl i)) = 1 by exact_mod_cast hh.symm)
  · rw [hd,Pi.add_apply]
    exact ⟨Nat.cast_le.mpr (Nat.le_add_right _ _),by simp [marks]; omega⟩

noncomputable def shifted (Y : Instance (Together ι π τ)) (d z : Apart ι π τ → ℕ) :=
  z + shift (cut Y) d z (marks d)

theorem shifted_layout (h : Layout (cut Y) d z H) [Fintype ι] [Fintype π] [Fintype τ] :
    Layout (cut Y) (d + marks d) (shifted Y d z) (H + excess (cut Y) d z (marks d)) :=
  h.increase (marks_le _)

variable [Fintype ι] [Fintype π] [Fintype τ]

noncomputable def p (Y : Instance (Together ι π τ)) (d z : Apart ι π τ → ℕ) :=
  excess (cut Y) d z (marks d)

theorem p_bound (h : Layout (cut Y) d z H)
    (hu : ∀ i, marks d i = 1 → u ≤ d i) : p Y d z * u ≤ H := by
  apply h.excess_bound
  intro i
  have hh := marks_small d i
  by_cases he : marks d i = 1
  · simpa [he] using hu i he
  · simp [show marks d i = 0 by omega]

theorem p_zero (h : Layout (cut Y) d z H) (he : ∀ i, marks d i = 0) : p Y d z = 0 := by
  have hh := p_bound (u := H+1) h (fun i hi => by rw [he] at hi; contradiction)
  by_contra hn
  have hu := Nat.mul_le_mul_right (H+1) (show 1 ≤ p Y d z by omega)
  rw [one_mul] at hu
  omega

noncomputable def rowRank (Y : Instance (Together ι π τ)) (d z : Apart ι π τ → ℕ) (H : ℕ) :=
  rank (H + p Y d z) (lifetime Y) (address (shifted Y d z))

theorem rowRank_le (Y : Instance (Together ι π τ)) (d z : Apart ι π τ → ℕ) (H : ℕ) :
    rowRank Y d z H ≤ (groups (lifetime Y)).card :=
  rank_groups _ _ _

theorem alternating_rows (hy : ∀ i, Y.height (.inr (.inl i)) = 2)
    (hd : (cut Y).Integral d) (h : Layout (cut Y) d z H) :
    Y.Feasible ((H + p Y d z + rowRank Y d z H + 1 : ℕ) : ℝ) :=
  alternating_even hy (rounded hd) (shifted_layout h) (generated_rank _ _ _)

theorem even_optimum (hy : ∀ i, Y.height (.inr (.inl i)) = 2)
    (hd : (cut Y).Integral d) (he : ∀ i, marks d i = 0) :
    opt Y ≤ opt (cut Y) + (groups (lifetime Y)).card + 1 := by
  obtain ⟨y,h⟩ := opt_feasible (cut Y)
  have hl := floor_layout hd h
  have hb := opt_le (alternating_rows hy hd hl)
  rw [p_zero hl he,add_zero,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hb
  exact hb.trans (add_le_add_left (add_le_add (Nat.floor_le h.nonneg)
    (Nat.cast_le.mpr (rowRank_le _ _ _ _))) _)

end DSA.Join.Rows
