/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplitTime
public import DSA.JoinSplitResult

@[expose] public section

/-!
# Exact upper and lower sweeps on binary tapes

Both tapes are computed from the normalized queue data. The
lower tape also accepts a table of reduced exponents for exact
evaluations of every state in the sequence. Its parameter is a
polynomial in Q, M and the ceiling of 1/a.
-/
namespace DSA.Join.BatchPair.SplitCode
open Batch Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def decode : Decoder requestCode :=
  Code.sourceDecoder.pair (((Decoder.nat.pair Decoder.nat).pair Decoder.unary).list)

def param (w : Machine.Tape) := bound (decode.decode w).1.1

def dispatch (x : ℕ × Machine.Tape) := Code.resultCode (solve (decode.decode x.2) x.1)

def machine (w : Machine.Tape) := dispatch (Batch.budget (param w),w)

theorem machine_time : Code.SingleCost param machine := by
  apply Code.Credit.generate (bound_time.comp decode.computableInPolyTime.fst'.fst')
  have hp := decode.computableInPolyTime.comp (snd encUnary encBits)
  exact (solve_time.comp (hp.prod (fst _ _))).of_enc_eq fun _ => rfl

variable {n : ℕ} {Y : Instance (Fin n)} {p : Params} {r : Fin n → Fin p.Q}
    (hr : Compatible Y p r) {e : Fin p.Q → ℕ} {c : Caps}

def input (Y : Instance (Fin n)) (p : Params) (r : Fin n → Fin p.Q) (c : Caps) :=
  requestCode (Code.source Y p r,c)

theorem cost (Y : Instance (Fin n)) (p : Params) (r : Fin n → Fin p.Q) (c : Caps) :
    param (input Y p r c) = peakBound p.Q p.M ⌈1/p.a⌉₊ := by
  rw [param,input,decode.decode_enc]
  rfl

theorem state_tape (he : e ≤ initial (Code.queues hr)) (hc : Spells hr c e)
    (hy : Y.peak = 1) :
    ∃ (H : ℚ) (x : Copies.Copy (tag (Code.queues hr)) e → ℚ),
      machine (input Y p r c) = Code.resultCode (H,(sequence hr e).map x) ∧
      (state (Code.queues hr) e).Fits (fun i => (x i:ℝ)) H ∧
      (H:ℝ) = opt (state (Code.queues hr) e) := by
  obtain ⟨x,ho,hf,hh⟩ := exact_result hr he hc hy
  refine ⟨_,x,?_,hf,hh⟩
  rw [machine,dispatch]
  simp only [param,input,decode.decode_enc]
  rw [← ho]
  rfl

theorem lower_tape (hc : Queue.Compatible Y r) (hy : Y.peak = 1) :
    let R := Code.queues (compatible_of_all (p := p) hc)
    ∃ (H : ℚ) (x : Copies.Copy (tag R) (initial R) → ℚ),
      machine (input Y p r []) = Code.resultCode
        (H,(sequence (compatible_of_all (p := p) hc) (initial R)).map x) ∧
      (lower R).Fits (fun i => (x i:ℝ)) H ∧ (H:ℝ) = opt (lower R) :=
  state_tape _ le_rfl (empty _ hc) hy

theorem intermediate_tape (he : e ≤ initial (Code.queues hr)) (hy : Y.peak = 1) :
    ∃ (H : ℚ) (x : Copies.Copy (tag (Code.queues hr)) e → ℚ),
      machine (input Y p r (options hr e)) = Code.resultCode (H,(sequence hr e).map x) ∧
      (state (Code.queues hr) e).Fits (fun i => (x i:ℝ)) H ∧
      (H:ℝ) = opt (state (Code.queues hr) e) :=
  state_tape hr he (spells hr e) hy

theorem upper_tape (hy : Y.peak = 1) :
    ∃ (H : ℚ) (x : Fin n → ℚ),
      Code.machine (Code.input Y p r) = Code.resultCode (H,List.ofFn x) ∧
      Y.Fits (fun i => (x i:ℝ)) H ∧ (H:ℝ) = opt (upper (Code.queues hr)) := by
  obtain ⟨x,ho,hf,hh⟩ := upper_program hr hy
  exact ⟨_,x,by rw [Code.machine_input,← ho],hf,hh⟩

end DSA.Join.BatchPair.SplitCode
