/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeFastInput

@[expose] public section

namespace DSA.Batch.Fast
open Machine Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! A single machine implementing the unrestricted queue corollary.
The estimate returned with the packing also excludes comparisons below
A/(1+5a), irrespective of whether the sufficient condition holds. -/

open Queue.Global
open Reduction (request)

def Correct (f : Tape → Tape) : Prop :=
  ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}
    (he : 0 < ε) (h1 : ε ≤ 1),
    ∃ (m : ℕ) (Z : Instance (Fin m)) (tag : Fin m → Label) (_ : Nonempty (Fin m)),
      m ≤ n^2 ∧ construct (request X (ε/4)) = Machine.rows Z ∧
      identify (request X (ε/4)) = List.ofFn tag ∧
      Limits (Rounding.accuracy (ε/4)) Z tag ∧
      ∀ {M : ℕ} (hm : 0 < M),
        let p := parameters he h1 hm tag
        param (input X ε M) = p.D ∧
        ∃ (A : ℚ) (z : Fin n → ℚ) (B : ℝ),
          f (input X ε M) = Code.resultCode (A,List.ofFn z) ∧
          X.Fits (fun i => (z i : ℝ)) B ∧
          (A:ℝ)/(1+5*(p.a:ℝ)) ≤ benchmark p (normalize Z) ∧
          (Good p (normalize Z) → X.Approx (1+ε) (fun i => (z i : ℝ)) B)

theorem machine_correct : Correct machine := by
  intro n hn X ε he h1
  obtain ⟨m,Z,tag,hmn,hn',hc,hi,hl,hrec⟩ :=
    Queue.Global.spec X (show 0 < ε/4 by positivity) (by linarith)
  let : Nonempty (Fin m) := ⟨⟨0,hmn⟩⟩
  refine ⟨m,Z,tag,inferInstance,hn',hc,hi,hl,?_⟩
  intro M hm
  let p := parameters he h1 hm tag
  obtain ⟨_,_,_,_,ht,_⟩ := hl
  obtain ⟨t,hu,hs⟩ := trial_input X Z tag he h1 hm hc hi ht
  have hp := param_input X Z (p := p) rfl hs
  obtain ⟨y,hy,hf,hb⟩ := Code.program_spec hu (normalized Z).le
  obtain ⟨α,hα,hg,hα'⟩ := comparison Z hf hb
  obtain ⟨z,B,hz,hz'⟩ := hrec α hα _ _ (recover_normalized Z hg)
  refine ⟨hp,(Code.program (Code.source (normalize Z) p t) (Batch.budget p.D)).1,z,B,?_,hz'.1,?_,?_⟩
  · rw [machine_input X Z hc hp hs hy,hz]
  · apply (div_le_iff₀ (by linarith [Contact.error p] : (0:ℝ) < 1+5*p.a)).mpr
    rw [mul_comm]
    exact hb
  intro h
  refine ⟨hz'.1,fun T hT => (hz'.2 T hT).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hT.choose_spec.nonneg
  have ha : (p.a:ℝ) = ε/128 := by simp [p,parameters]
  rw [hα' h,mul_comm,Rat.cast_div,Rat.cast_ofNat]
  change (1+(ε:ℝ)/4)*(1+5*(p.a:ℝ))^2 ≤ _
  rw [ha]
  exact ratio (by exact_mod_cast he.le) (by exact_mod_cast h1)

end DSA.Batch.Fast

namespace DSA

/-- Queue reduction and batch search on the original rational encoding.
The cost uses the actual number of generated queue labels for each
instance and the binary bound M supplied with that instance. -/
theorem fast_queue_on_tapes :
    ∃ f, Batch.Fast.Correct f ∧ Batch.Code.SingleCost Batch.Fast.param f :=
  ⟨Batch.Fast.machine,Batch.Fast.machine_correct,Batch.Fast.machine_time⟩

end DSA
