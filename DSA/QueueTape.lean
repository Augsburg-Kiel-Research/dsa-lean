/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueReduction
public import DSA.QueueAddressTape

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer
open Machine.Boxing (Item itemCode)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! Theorem 4 on binary tapes.

The two lists returned by the first machine have the same ordering.
Each label spells out the height and the four components of the queue
key. Sorting a fiber by start, then by stop, gives a queue. The second
machine takes the original input and a list of rational positions for
the constructed instance. -/

open Reduction

theorem prepare_time : ComputableInPolyTime prepare roundInputCode roundInputCode := by
  have hp := fst encUnary Machine.dataCode
  have hd := unary_mul' (const 4) hp
  have hq := rat_div' (const 1) (rat_mul' (const 4) (rat_natCast.comp (unary_to_binary.comp hp)))
  exact hd.prod (hq.prod (snd _ _).snd')

theorem run_time : ComputableInPolyTime run roundInputCode taskCode :=
  (fst _ _).prod (construction_time.comp prepare_time)

theorem construct_time : ComputableInPolyTime construct roundInputCode (encList rowCode) :=
  outputRows_time.comp run_time

theorem identify_time : ComputableInPolyTime identify roundInputCode (encList labelCode) :=
  labels_time.comp run_time

theorem restore_time : ComputableInPolyTime restore recoveryCode outputCode := by
  have hp := fst roundInputCode outputCode
  have hr := recover_time.comp ((run_time.comp hp).prod (snd _ _))
  exact recovery_time.comp ((prepare_time.comp hp).prod hr)

abbrev resultCode := encProd (encList rowCode) (encList labelCode)

def package (p : ℕ × Tape) :=
  let s := (p.1,decoder.decode p.2)
  resultCode (construct s,identify s)

def instanceTape (w : Tape) := package (precisionOf w,w)

theorem package_time : ComputableInPolyTime package (encProd encUnary encBits) encBits := by
  have hd := (fst encUnary encBits).prod (decoder.computableInPolyTime.comp (snd _ _))
  exact ((construct_time.prod identify_time).comp hd).of_enc_eq fun _ => rfl

theorem instanceTape_time : PolynomialCost instanceTape encBits encBits parameter := by
  unfold instanceTape
  rw [funext precision_eq]
  exact Unary.generate parameter_time package_time

theorem instanceTape_eq {n : ℕ} (X : Instance (Fin n)) (ε : ℚ) :
    instanceTape (input ε X) = resultCode (construct (request X ε),identify (request X ε)) := by
  rw [instanceTape,precision_eq,parameter_input,package]
  simp only [input,decoder.decode_enc]
  rfl

end DSA.Queue.Global

namespace DSA.Queue
open Global Machine Reduction Turing.MultiTapeTM

def TapeReduction : Prop :=
  ∃ (f : Tape → Tape) (g : Tape × Tape → Tape),
    PolynomialCost f encBits encBits parameter ∧
    PolynomialCost g (encProd encBits encBits) encBits (parameter ∘ Prod.fst) ∧
    ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (Z : Instance (Fin m)) (id : Fin m → Label), 0 < m ∧ m ≤ n^2 ∧
        f (input ε X) = resultCode (Machine.rows Z,List.ofFn id) ∧
        Limits (Rounding.accuracy ε) Z id ∧
        ∀ (α : ℝ), 1 ≤ α → ∀ (y : Fin m → ℚ) (C : ℝ),
          Z.Approx α (fun i => (y i : ℝ)) C →
          ∃ (z : Fin n → ℚ) (B : ℝ), g (input ε X,output y) = output z ∧
            X.Approx (α * (1+ε)) (fun i => (z i : ℝ)) B

theorem tape_reduction : TapeReduction := by
  refine ⟨instanceTape,recoverTape Global.restore,instanceTape_time,
    recoverTape_time Global.restore_time,?_⟩
  intro n hn X ε hε h1
  obtain ⟨m,Z,id,hm,hl,he,hg,hs,hy⟩ := Global.spec X hε h1
  refine ⟨m,Z,id,hm,hl,?_,hs,?_⟩
  · rw [instanceTape_eq,he,hg]
  intro α hα y C h
  obtain ⟨z,B,hz,hz'⟩ := hy α hα y C h
  exact ⟨z,B,by rw [recoverTape_eq,hz]; rfl,hz'⟩

end DSA.Queue

namespace DSA

/-- Theorem 4 of Jansen and Mömke, [Hexagon 2612.11505v1](https://hexagonmath.org/2612.11505v1). -/
theorem queue_reduction_on_tapes : Queue.TapeReduction := Queue.tape_reduction

end DSA
