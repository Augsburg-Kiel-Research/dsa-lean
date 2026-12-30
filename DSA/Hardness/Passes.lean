/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.TestFlow

@[expose] public section

/-!
# Rank and coordinate passes

A forward pass uses the most significant bit first. The exit pass
reads the same bits in the other order. Its comparison for bit j
therefore occurs at the opposite end of the sequence.
-/

namespace DSA.Hardness.Tests.History
open Ranks

variable {m q U n L : ℕ} {Room : Type} {h : History m Room}
    {a b : Fin 4} {v W : Fin 3 → Fin m → Fin q} {g : Fin 3}

def Check (h : History m Room) (a b : Fin 4) (j t : ℕ) :=
  ∀ r, digit (h.x (t+2) a r).val j ≤ digit (h.x (t+2) b r).val j

theorem enter_bits (hu : 6 ≤ U) (hne : a ≠ b) (init : h.Normal U n)
    (run : Along (h.Step q U) n (enter m L a b)) :
    h.Normal U (n+4*L) ∧ ∀ j < L, h.Check b a (L-(j+1)) (n+4*j) :=
  loop (fun j => test b a (rankBit m (L-(j+1))) (rankBit m (L-(j+1))))
    (fun j => h.Check b a (L-(j+1))) (fun _ => rfl)
    (fun _ _ => comparison hu (Ne.symm hne)) init run

theorem leave_bits (hu : 6 ≤ U) (hne : a ≠ b) (init : h.Normal U n)
    (run : Along (h.Step q U) n (leave m L a b)) :
    h.Normal U (n+4*L) ∧ ∀ j < L, h.Check a b j (n+4*j) :=
  loop (fun j => test a b (rankBit m j) (rankBit m j))
    (fun j => h.Check a b j) (fun _ => rfl)
    (fun _ _ => comparison hu hne) init run

def Reports (h : History m Room) (v W : Fin 3 → Fin m → Fin q) (g : Fin 3) (j t : ℕ) :=
  ∀ r, digit (v g (h.x (t+2) 1 r)).val j ≤ digit (W g (h.x (t+2) 2 r)).val j ∧
    digit (W g (h.x (t+6) 2 r)).val j ≤ digit (v g (h.x (t+6) 1 r)).val j

theorem value_bits (hu : 6 ≤ U) (init : h.Normal U n)
    (run : Along (h.Step q U) n (values v W L g)) :
    h.Normal U (n+8*L) ∧ ∀ j < L, h.Reports v W g (L-(j+1)) (n+8*j) := by
  refine loop (fun j => both v W g (L-(j+1)))
    (fun j => h.Reports v W g (L-(j+1))) (fun _ => rfl) ?_ init run
  intro j t hi ht
  rw [both, along_append, length_test] at ht
  obtain ⟨mid,fwd⟩ := comparison hu (by decide : (1 : Fin 4) ≠ 2) hi ht.1
  obtain ⟨last,bwd⟩ := comparison hu (by decide : (2 : Fin 4) ≠ 1) mid ht.2
  exact ⟨last,fun r => ⟨fwd r,bwd r⟩⟩

/-- All height and comparison information for a single coordinate. -/
theorem phase_bits (hu : 6 ≤ U) (init : h.Normal U n)
    (run : Along (h.Step q U) n (phase v W L g)) :
    h.Normal U (n+16*L) ∧
    (∀ j < L, h.Check 3 2 (L-(j+1)) (n+4*j)) ∧
    (∀ j < L, h.Reports v W g (L-(j+1)) (n+4*L+8*j)) ∧
    (∀ j < L, h.Check 2 3 j (n+12*L+4*j)) := by
  rw [phase,along_append,along_append,List.length_append,length_enter,length_values,
    show 4*L+8*L = 12*L by omega] at run
  obtain ⟨mid,left⟩ := enter_bits hu (by decide : (2 : Fin 4) ≠ 3) init run.1.1
  obtain ⟨after,inner⟩ := value_bits hu mid run.1.2
  rw [show n+4*L+8*L = n+12*L by omega] at after
  obtain ⟨last,right⟩ := leave_bits hu (by decide : (2 : Fin 4) ≠ 3) after run.2
  rw [show n+12*L+4*L = n+16*L by omega] at last
  exact ⟨last,left,inner,right⟩

end DSA.Hardness.Tests.History
