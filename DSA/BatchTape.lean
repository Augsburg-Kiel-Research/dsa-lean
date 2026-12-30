/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeObjectsTime
public import DSA.BatchTapeSpec
public import DSA.BatchTapePadding

@[expose] public section

namespace DSA.Batch.Code
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! The search with consecutive batches on binary tapes.

Input comprises a, Q, M, rational records in label order and an integer
queue number for every label. Large jobs may be given any queue number.
The output contains the achieved height and one bottom per input label.
The comparison rectangles and overflow allocation are absent from the
input. -/

def sourceDecoder : Decoder sourceCode :=
  (Decoder.rat.pair (Decoder.nat.pair Decoder.nat)).pair
    (rowDecoder.list.pair Decoder.nat.list)

def param (w : Tape) := degree (sourceDecoder.decode w).1

def dispatch (x : ℕ × Tape) := resultCode (program (sourceDecoder.decode x.2) x.1)

def machine (w : Tape) := dispatch (Batch.budget (param w),w)

theorem param_time : ComputableInPolyTime param encBits encNat :=
  degree_time.comp sourceDecoder.computableInPolyTime.fst'

theorem dispatch_time : ComputableInPolyTime dispatch (encProd encUnary encBits) encBits := by
  have hp := sourceDecoder.computableInPolyTime.comp (snd encUnary encBits)
  exact (program_time.comp (hp.prod (fst _ _))).of_enc_eq fun _ => rfl

theorem machine_time : SingleCost param machine := Credit.generate param_time dispatch_time

variable {n : ℕ} {X : Instance (Fin n)} {p : Params} {tag : Fin n → Fin p.Q}

def input (X : Instance (Fin n)) (p : Params) (tag : Fin n → Fin p.Q) :=
  sourceCode (source X p tag)

theorem param_input (X : Instance (Fin n)) (p : Params) (tag : Fin n → Fin p.Q) :
    param (input X p tag) = p.D := by
  rw [param,input,sourceDecoder.decode_enc]
  rfl

theorem machine_input (X : Instance (Fin n)) (p : Params) (tag : Fin n → Fin p.Q) :
    machine (input X p tag) = resultCode (program (source X p tag) (Batch.budget p.D)) := by
  rw [machine,param_input,dispatch]
  simp only [input,sourceDecoder.decode_enc]

def Correct (f : Tape → Tape) : Prop :=
  ∀ {n : ℕ} (X : Instance (Fin n)) (p : Params) (tag : Fin n → Fin p.Q),
    X.peak ≤ 1 → Compatible X p tag →
    ∃ (A : ℚ) (y : Fin n → ℚ), f (input X p tag) = resultCode (A,List.ofFn y) ∧
      X.Fits (fun i => (y i:ℝ)) A ∧ (A:ℝ) ≤ (1+5*(p.a:ℝ))*benchmark p X

theorem machine_correct : Correct machine := by
  intro n X p tag hx ht
  obtain ⟨y,he,hf,hb⟩ := program_spec ht hx
  refine ⟨_,y,?_,hf,hb⟩
  rw [machine_input,← he]

end DSA.Batch.Code

namespace DSA

/-- Search independent of the comparison rectangles. The parameter
is D = ⌈QM/a²⌉. For fixed constants A, b, c the bit bound is
c · 2^(A D (⌊log₂ D⌋+1)) · (L+1)^b on every input tape. -/
theorem batch_search_on_tapes :
    ∃ f, Batch.Code.Correct f ∧ Batch.Code.SingleCost Batch.Code.param f :=
  ⟨Batch.Code.machine,Batch.Code.machine_correct,Batch.Code.machine_time⟩

end DSA
