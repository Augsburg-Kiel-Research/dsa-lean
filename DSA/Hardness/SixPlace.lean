/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Six

@[expose] public section

/-!
# Placing the suffix directly in the middle halves of the tour blocks
-/

namespace DSA.Hardness.Grid
open Finset Spacing Three.Array.Tour

variable {m q u a : ℕ} {I : Type}

theorem plain_packed (ha : 0 < a) :
    (plain (Block u) (show 0 < 2*a by omega)).P.Packed
      (fun r => (4*index r+1)*a) (4*(2*u^2)*a) := by
  refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro r
    change (((4*index r+1)*a : ℕ) : ℝ) + (((2*a : ℕ) : ℚ) : ℝ) ≤ ((4*(2*u^2)*a : ℕ) : ℝ)
    rw [Rat.cast_natCast]
    have h : (4*index r+1)*a + 2*a ≤ 4*(2*u^2)*a := by
      rw [← Nat.add_mul]
      have := index_lt r
      exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h
  · intro r s hne _
    have sep : (4*index r+1)*a + 2*a ≤ (4*index s+1)*a ∨
        (4*index s+1)*a + 2*a ≤ (4*index r+1)*a := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      have hn : index r ≠ index s := fun e => hne (index_inj e)
      rcases lt_or_gt_of_ne hn with h | h
      · exact .inl (Nat.mul_le_mul_right _ (by omega))
      · exact .inr (Nat.mul_le_mul_right _ (by omega))
    change (((4*index r+1)*a : ℕ) : ℝ) + (((2*a : ℕ) : ℚ) : ℝ) ≤ ((4*index s+1)*a : ℕ) ∨
      (((4*index s+1)*a : ℕ) : ℝ) + (((2*a : ℕ) : ℚ) : ℝ) ≤ ((4*index r+1)*a : ℕ)
    rw [Rat.cast_natCast]
    exact_mod_cast sep

theorem simple_place (hu : 0 < u) (ha : 0 < a) (S : Prefix I)
    (he : m = 2*u^2) (lay : S.Layout m (2*a)) :
    ∃ z, (tape hu ha (simple ha S)).Packed z (4*(2*u^2)*a) := by
  let P := (plain (Block u) (show 0 < 2*a by omega)).P
  have hr : (reds P).card = m := (plain_red (Block u) _).trans ((block_card _).trans he.symm)
  obtain ⟨y,hp,hi⟩ := place_layout P S (plain_packed ha) (plain_uniform (Block u) _) hr lay
  refine place hu ha (simple ha S) hp (fun _ => rfl) ?_
  rintro (r|i)
  · exact ⟨r,le_rfl,le_rfl⟩
  · obtain ⟨r,lo,up⟩ := hi i
    exact ⟨r,lo,up⟩

variable {v W : Fin 3 → Fin m → Fin q}

theorem six_place (hu : 0 < u) (plan : Plan v W 1) (L : ℕ) (hm : 0 < m)
    (he : m = 2*u^2) : ∃ z, (six hu v W L hm).Packed z (48*m) := by
  obtain ⟨lay⟩ := Tests.program_layout plan L hm (by decide : 6 ≤ 6)
  rw [show 48*m = 4*(2*u^2)*12 by rw [he]; ring]
  exact simple_place hu (by decide : 0 < 12) (sixTests v W L hm).tape he lay

theorem six_peak (hu : 0 < u) (hw : Lists v W) (L : ℕ) (hm : 0 < m)
    (he : m = 2*u^2) : (six hu v W L hm).input.peak = ((48*m : ℕ) : ℚ) := by
  rw [show 48*m = 4*(2*u^2)*12 by rw [he]; ring]
  refine simple_peak hu (by decide : 0 < 12) (sixTests v W L hm).tape ?_
  rw [← he]
  exact (Tests.program_peak hw L hm (by decide : 6 ≤ 6)).le

end DSA.Hardness.Grid
