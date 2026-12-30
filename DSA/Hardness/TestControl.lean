/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.TestLock
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The nested rank tests

The triple lock surrounds all three phases, including both class
changes. Each coordinate lock surrounds only its own value tests.
-/

namespace DSA.Hardness.Tests.History
open Ranks

variable {m q U L : ℕ} {Room : Type} {h : History m Room}
    {v W : Fin 3 → Fin m → Fin q}

def beginAt (L : ℕ) (g : Fin 3) := 4*L + g.val*(16*L+2)

theorem begin_next (L : ℕ) (g : Fin 2) :
    beginAt L g.succ = beginAt L g.castSucc + 16*L + 2 := by
  simp only [beginAt,Fin.val_succ,Fin.val_castSucc,Nat.succ_mul]
  omega

theorem limits (L : ℕ) (g : Fin 3) :
    4*L ≤ beginAt L g ∧ beginAt L g + 16*L ≤ 52*L+4 := by
  have hh := Nat.mul_le_mul_right (16*L+2) (show g.val ≤ 2 by omega)
  unfold beginAt
  omega

structure Control (h : History m Room) (U L : ℕ) (v W : Fin 3 → Fin m → Fin q) : Prop where
  all : h.Run q U (program v W L)
  triple : h.Locked 1 0 (4*L) (52*L+4)
  part : ∀ g, Along (h.Step q U) (beginAt L g) (phase v W L g)
  change : ∀ g : Fin 2, Along (h.Step q U) (beginAt L g.castSucc+16*L) (sync m)
  coord : ∀ g, h.Locked 2 3 (beginAt L g+4*L) (beginAt L g+12*L)
  reports : ∀ g j, j < L → h.Reports v W g (L-(j+1)) (beginAt L g+4*L+8*j)

theorem control (hu : 6 ≤ U) (hL : m ≤ 2^L) (run : h.Run q U (program v W L)) :
    h.Control U L v W := by
  have instr := run.instr
  simp only [program, along_append, List.length_append, length_enter, length_phase,
    length_sync, zero_add] at instr
  obtain ⟨⟨⟨⟨⟨⟨enterT,zero⟩,s₁⟩,one⟩,s₂⟩,two⟩,leaveT⟩ := instr
  have b₀ : 4*L = beginAt L 0 := by simp [beginAt]
  have b₁ : 4*L+16*L+2 = beginAt L 1 := by simp [beginAt,Nat.add_assoc]
  have b₂ : 4*L+16*L+2+16*L+2 = beginAt L 2 := by
    simp [beginAt]; omega
  obtain ⟨mid,left⟩ := enter_bits hu (by decide : (1 : Fin 4) ≠ 0) run.initial enterT
  simp only [zero_add] at mid left
  have p₀ := phase_bits hu mid zero
  have p₁ := phase_bits hu (sync_end p₀.1 s₁) one
  have p₂ := phase_bits hu (sync_end p₁.1 s₂) two
  obtain ⟨_,right⟩ := leave_bits hu (by decide : (1 : Fin 4) ≠ 0) p₂.1 leaveT
  rw [show 4*L+16*L+2+16*L+2+16*L = 52*L+4 by omega] at right
  have triple : h.Locked 1 0 (4*L) (52*L+4) := by
    have hh := locked hL run.instr (triple_order v W L 1 (.inr rfl))
      (triple_order v W L 0 (.inl rfl)) rfl rfl (e := 52*L+4)
      (by rw [length_program];omega) (by simpa only [zero_add] using left) right
    simpa only [zero_add] using hh
  have part (g : Fin 3) : Along (h.Step q U) (beginAt L g) (phase v W L g) := by
    fin_cases g
    · exact b₀ ▸ zero
    · rw [show (⟨1,by decide⟩ : Fin 3) = 1 by rfl,← b₁]
      exact one
    · rw [show (⟨2,by decide⟩ : Fin 3) = 2 by rfl,← b₂]
      exact two
  have first (g : Fin 3) : h.Normal U (beginAt L g) := by
    fin_cases g
    · exact b₀ ▸ mid
    · exact b₁ ▸ sync_end p₀.1 s₁
    · exact b₂ ▸ sync_end p₁.1 s₂
  refine ⟨run,triple,part,?_,?_,fun g => (phase_bits hu (first g) (part g)).2.2.1⟩
  · intro g
    fin_cases g
    · change Along _ (beginAt L 0+16*L) _
      rw [← b₀]
      exact s₁
    · change Along _ (beginAt L 1+16*L) _
      rw [← b₁]
      exact s₂
  · intro g
    have e := phase_bits hu (first g) (part g)
    exact locked hL (part g) (phase_order _ _ _ _ _) (phase_order _ _ _ _ _) rfl rfl
      (by rw [length_phase];omega) e.2.1 e.2.2.2

end DSA.Hardness.Tests.History
