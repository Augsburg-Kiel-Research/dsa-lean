/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinAnswer
public import DSA.JoinProgramTime

@[expose] public section

/-!
# Reduction to one queue of equal pairs on binary tapes

An affirmative local estimate yields a deterministic machine
on the original unrestricted instances. The time and space use
one exponential in a polynomial in the accuracy parameter and a
fixed polynomial in the binary input length.
-/
namespace DSA.Join.BatchPair.Tape
open Batch Machine
open Turing.MultiTapeTM

def algorithm (M : ℕ → ℕ) (w : Machine.Tape) :=
  dispatch M (Batch.budget (degree M (precisionOf w)),w)

variable {M : ℕ → ℕ}

theorem correct (hs : Sufficient M) : Machine.Correct (algorithm M) := by
  intro n X ε he h1
  let d := Rounding.accuracy ε
  have hd : 0 < d := Rounding.accuracy_pos he
  have hm := hs.positive d hd
  have hD : d ≤ degree M d := by
    have hu : d ≤ accuracy d := Nat.le_mul_of_pos_left _ (by decide)
    apply (hu.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hm)
  have ht : d ≤ Batch.budget (degree M d) := by
    apply hD.trans
    unfold Batch.budget
    apply Nat.lt_two_pow_self.le.trans
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2709)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨y,H,hy,hh,hi⟩ := run_correct hs X he h1 (show 1/ε ≤ d from Nat.le_ceil _)
  have hp : precisionOf (Machine.input ε X) = d := by rw [precision_eq,parameter_input]
  refine ⟨y,H,?_,hh,hi⟩
  rw [algorithm,hp,dispatch,capped_eq (hp.le.trans ht),hp]
  simp only [Machine.input,decoder.decode_enc,hy,Machine.output]

theorem time (hp : Polynomial M) :
    Code.SingleCost (degree M ∘ parameter) (algorithm M) := by
  unfold algorithm
  rw [funext precision_eq]
  exact Code.Credit.generate ((degree_poly hp).time.comp parameter_time) (dispatch_time hp)

/-- Explicit cost statement on every tape, including noncanonical
inputs and the zero-label case. -/
def Single : Prop :=
  ∃ (f : Machine.Tape → Machine.Tape) (e : ℕ → ℕ) (b c : ℕ),
    Machine.Correct f ∧ PolyBounded id e ∧
    ComputableTidilyInTimeAndSpace f encBits encBits
      (fun w => c * (2^e (parameter w) * (w.length+1)^b))
      (fun w => c * (2^e (parameter w) * (w.length+1)^b))

theorem single (hp : Polynomial M) (hs : Sufficient M) : Single := by
  obtain ⟨a,b,c,hm⟩ := time hp
  have hd := (degree_poly hp).bound
  have hl : PolyBounded id (fun d => (degree M d).log2) := hd.mono fun _ => Nat.log2_le_self _
  exact ⟨algorithm M,fun d => a*degree M d*((degree M d).log2+1),b,c,
    correct hs,((PolyBounded.const a).mul hd).mul (hl.add (PolyBounded.const 1)),hm⟩

end DSA.Join.BatchPair.Tape

namespace DSA.Join.BatchPair

/-- The reduction is unconditional. The premise is the local
inequality, with a possible polynomial dependence on queue count. -/
theorem one_queue_reduction {c m d : ℕ} (law : LocalLaw c m d) (hd : 0 < d) :
    Tape.Single :=
  Tape.single (Tape.choice_poly c m d) (Tape.sufficient law hd)

end DSA.Join.BatchPair
