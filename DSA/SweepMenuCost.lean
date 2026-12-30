/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepMenuSpec

@[expose] public section

/-!
# A uniform sweep on object triples

The input contains only the accuracy and the list of triples. The machine
computes its own table bound and all address options before running the
sweep. It returns zero or one list of pairs of object and option indices.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial DSA.Address
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def evaluateRows (p : InputRows) : Output :=
  evaluate ((p.1,(build p).1),(build p).2)

def degree (p : ℕ × Tape) := min p.1 (1024*precisionOf p.2)

def withRows (prepare : ℕ × Tape → List Row) (p : ℕ × Tape) : Tape :=
  answerCode (evaluateRows (p.1,degree p,prepare p))

def objectSweep (w : Tape) :=
  withRows (fun p => (decoder.decode p.2).2) (Padding.pad searchExponent (precisionOf w),w)

theorem evaluateRows_time : ComputableInPolyTime evaluateRows inputRowsCode answerCode :=
  evaluate_time.comp (((fst _ _).prod build_time.fst').prod build_time.snd')

theorem degree_time : ComputableInPolyTime degree (encProd encUnary encBits) encUnary :=
  binary_min_unary' (fst _ _) (binary_mul' (const 1024) (precision_time.comp (snd _ _)))

theorem withRows_time {prepare : ℕ × Tape → List Row}
    (hp : ComputableInPolyTime prepare (encProd encUnary encBits) (encList rowCode)) :
    ComputableInPolyTime (withRows prepare) (encProd encUnary encBits) encBits :=
  (evaluateRows_time.comp ((fst _ _).prod (degree_time.prod hp))).of_enc_eq fun _ => rfl

theorem with_objects {prepare : ℕ × Tape → List Row}
    (hp : ComputableInPolyTime prepare (encProd encUnary encBits) (encList rowCode)) :
    EPTASCost parameter (fun w => withRows prepare (Padding.pad searchExponent (precisionOf w),w)) :=
  parameter_padding (A := searchExponent) (by unfold searchExponent; omega) (withRows_time hp)

theorem objectSweep_time : EPTASCost parameter objectSweep :=
  with_objects (decoder.computableInPolyTime.snd'.comp (snd _ _))

variable {n : ℕ} {ε : ℚ}

theorem degree_le (d : ℕ) : 1024*d ≤ Padding.pad searchExponent d := by
  apply le_trans _ (Padding.single_le_pad _ _)
  apply le_trans _ (Padding.exponent_le _ _)
  exact Nat.mul_le_mul (by unfold searchExponent; omega) (Nat.le_succ _)

theorem degree_input (ε : ℚ) (Z : Instance (Fin n)) :
    degree (Padding.pad searchExponent (precisionOf (input ε Z)),input ε Z) = Sweep.D ε := by
  simp only [degree,precision_eq,parameter_input,min_eq_right (degree_le _)]
  rfl

theorem allowance (hε : 0 < ε) :
    EnoughSpace (Sweep.D ε) (Padding.pad searchExponent (Rounding.accuracy ε)) := by
  let D := Sweep.D ε
  let S := base D
  have hs : 0 < S := Address.base_pos (degree_large hε)
  have ht : tinyDen D S ≤ single 1802240000 (Rounding.accuracy ε) :=
    tiny_single (Rounding.accuracy_pos hε)
  intro j hj
  calc
    count S j ≤ count S (D+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) hj)
    _ ≤ 10^5*S^2*count S (D+1) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ precision D S := Nat.le_mul_of_pos_right _ (destinations_pos _ _)
    _ ≤ tinyDen D S := Nat.le_self_pow (by decide : 40 ≠ 0) _
    _ ≤ _ := ht.trans ((Nat.pow_le_pow_right (by positivity)
      (Nat.mul_le_mul_right _ (by unfold searchExponent; omega))).trans (Padding.single_le_pad _ _))

theorem allowance_table (hε : 0 < ε) :
    (cap (Sweep.D ε)+1)^(activeBound (Sweep.D ε)) ≤
      Padding.pad searchExponent (Rounding.accuracy ε) := by
  have hk : activeBound (Sweep.D ε) ≤ single (1802240000 + 1) (Rounding.accuracy ε) :=
    (Nat.mul_le_mul_left 2 (tiny_single (Rounding.accuracy_pos hε))).trans (single_double _ _)
  exact width_bound hk (arity_le (degree_large hε))

def labels (Z : Instance (Fin n)) (x : Fin n → ℕ) : List (ℕ × ℕ) :=
  (Z.arrivals (List.finRange n)).reverse.map fun i => (i.val,x i)

noncomputable def plan (hε : 0 < ε) (Z : Instance (Fin n)) :=
  Sweep.assign Z ((layout (degree_large hε) Z).rules Z) (cap (Sweep.D ε)) (List.finRange n)

theorem evaluateRows_eq (hε : 0 < ε) (Z : Instance (Fin n))
    (hl : ∀ t, (Z.live t).card ≤ activeBound (Sweep.D ε)) :
    evaluateRows (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,rows Z) =
      ((plan hε Z).map (labels Z)).toList := by
  rw [evaluateRows,build_eq (degree_large hε) (allowance hε) Z]
  change evaluate (raw Z (layout (degree_large hε) Z) (cap (Sweep.D ε))
    (Padding.pad searchExponent (Rounding.accuracy ε)) (List.finRange n)) = _
  rw [evaluate, compile_eq,
    run_eq Z _ _ (List.nodup_finRange _) hl (allowance_table hε),final_table,plan]
  cases Sweep.assign Z _ _ _ with
  | none => rfl
  | some x => simp [addresses_witness,labels]

theorem objectSweep_input (hε : 0 < ε) (Z : Instance (Fin n))
    (hl : ∀ t, (Z.live t).card ≤ activeBound (Sweep.D ε)) :
    objectSweep (input ε Z) = answerCode (((plan hε Z).map (labels Z)).toList) := by
  rw [objectSweep,withRows,degree_input,precision_eq,parameter_input]
  simp only [input,decoder.decode_enc,evaluateRows_eq hε Z hl]

theorem objectSweep_accepts (hε : 0 < ε) (Z : Instance (Fin n))
    (hl : ∀ t, (Z.live t).card ≤ activeBound (Sweep.D ε)) :
    objectSweep (input ε Z) ≠ answerCode [] ↔
      ∃ x, (layout (degree_large hε) Z).Admissible Z (cap (Sweep.D ε)) x := by
  rw [objectSweep_input hε Z hl,ne_eq,answerCode.injective.eq_iff,plan,
    ← (layout (degree_large hε) Z).search_iff Z _ (List.nodup_finRange _) List.mem_finRange]
  cases Sweep.assign Z _ _ _ <;> simp

theorem accepts_of_ranked {ι γ : Type} [Fintype ι] [Fintype γ] {X : Instance ι} {H : ℚ}
    {T : Parameters.Trial X (Sweep.D ε) H} {Y : Instance γ} {g a}
    (hε : 0 < ε) (h : T.GridPlacement g a)
    (hc : Box.Compressed (T.tinyFamily T.root) (tau (Sweep.D ε)) Finset.univ Y)
    (e : Fin n ≃ T.Object γ) :
    objectSweep (input ε (relabel (T.objects Y) e)) ≠ answerCode [] :=
  (objectSweep_accepts hε _ (fun t => (relabel_live _ e t).le.trans
    (T.objects_live hc t))).mpr (h.relabel_admissible hc e)

end DSA.Machine.SweepTape
