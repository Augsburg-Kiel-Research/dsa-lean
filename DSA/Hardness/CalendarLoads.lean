/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.CensusTime
public import DSA.Hardness.SpliceLoad

@[expose] public section

/-!
# Bounding the load between checkpoints

In a step that takes more than one slot, we require all height changes
to have the same weak direction. Different ranks may switch at different
times. Each active height is then bounded by the height at the same end
of the step, so the checkpoint bounds suffice for the entire calendar.
-/

namespace DSA.Hardness.Calendar
open Finset

variable {m : ℕ} (C : Calendar m) {K : ℕ}

def Simple (n : ℕ) : Prop :=
  C.span (n+1) = 1 ∨
    (∀ a x, C.tape.height (C.current n a x) ≤ C.tape.height (C.current (n+1) a x)) ∨
    (∀ a x, C.tape.height (C.current (n+1) a x) ≤ C.tape.height (C.current n a x))

theorem first_checkpoint : C.checkpoint 0 = 0 := by
  simp [checkpoint, time, C.instant]

/-- Every slot after the initial checkpoint is in one of the later steps. -/
theorem locate (t : ℕ) (ht : t ≤ C.tape.T) :
    t = C.checkpoint 0 ∨ ∃ n, n+1 ≤ C.last ∧ ∃ d,
      d < C.span (n+1) ∧ t = C.time (n+1)+d := by
  change t ≤ C.checkpoint C.last at ht
  generalize C.last = p at ht ⊢
  induction p with
  | zero =>
    rw [C.first_checkpoint] at ht ⊢
    exact .inl (by omega)
  | succ p ih =>
    by_cases h : t ≤ C.checkpoint p
    · rcases ih h with h₀ | ⟨n,hn,rest⟩
      · exact .inl h₀
      · exact .inr ⟨n,hn.trans (Nat.le_succ p),rest⟩
    · have h₁ := C.checkpoint_succ p
      have h₂ := C.checkpoint_succ (p+1)
      rw [C.time_succ (p+1)] at h₂
      refine .inr ⟨p,le_rfl,t-C.time (p+1),?_,?_⟩ <;> omega

theorem active_card (t : ℕ) (ht : t ≤ C.tape.T) :
    (C.tape.input.live t).card = 4*m := by
  rcases C.locate t ht with rfl | ⟨n,hn,d,hd,rfl⟩
  · exact C.live_card 0 (Nat.zero_le _)
  · exact C.during_card n hn d hd

private theorem slot_le (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (hd : d < C.span (n+1))
    (simple : C.Simple n)
    (le : ∀ j, j ≤ C.last → (∑ a, ∑ x, C.tape.height (C.current j a x)) ≤ K) :
    (∑ i ∈ C.tape.input.live (C.time (n+1)+d : ℕ), C.tape.height i) ≤ K := by
  rcases simple with instant | grows | shrinks
  · have eq := C.checkpoint_succ (n+1)
    rw [C.time_succ (n+1)] at eq
    rw [show C.time (n+1)+d = C.checkpoint (n+1) by omega, C.live_sum (n+1) hn]
    exact le _ hn
  · rw [C.during_sum n hn d hd]
    refine le_trans ?_ (le _ hn)
    refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
    unfold during
    split
    · exact le_rfl
    · exact grows a x
  · rw [C.during_sum n hn d hd]
    refine le_trans ?_ (le n (by omega))
    refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
    unfold during
    split
    · exact shrinks a x
    · exact le_rfl

theorem load_of_simple (single : ∀ n, n+1 ≤ C.last → C.Simple n)
    (le : ∀ n, n ≤ C.last → (∑ a, ∑ x, C.tape.height (C.current n a x)) ≤ K)
    (t : ℕ) (ht : t ≤ C.tape.T) : C.tape.input.load t ≤ (K : ℚ) := by
  rw [C.tape.load_nat, Nat.cast_le]
  rcases C.locate t ht with rfl | ⟨n,hn,d,hd,rfl⟩
  · rw [C.live_sum 0 (Nat.zero_le _)]
    exact le _ (Nat.zero_le _)
  · exact C.slot_le n hn d hd (single n hn) le

theorem peak_of_simple (single : ∀ n, n+1 ≤ C.last → C.Simple n)
    (le : ∀ n, n ≤ C.last → (∑ a, ∑ x, C.tape.height (C.current n a x)) ≤ K)
    (full : (∑ a, ∑ x, C.tape.height (C.current 0 a x)) = K) :
    C.tape.input.peak = (K : ℚ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨t,ht,eq⟩ := C.tape.peak_at_slot
    exact eq.le.trans (C.load_of_simple single le t ht)
  · have h := C.tape.input.load_le_peak (C.checkpoint 0)
    rw [C.tape.load_nat, C.live_sum 0 (Nat.zero_le _), full] at h
    exact h

end DSA.Hardness.Calendar
