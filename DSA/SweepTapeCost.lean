/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTapeSort
public import DSA.SweepParameter
public import DSA.SearchSize

@[expose] public section

/-!
# Uniform tape machine for the sweep of a prepared trial

The input contains the binary accuracy parameter and the object and
choice records. The table bound is computed inside the machine. The
conclusion includes sorting, checking all simultaneous constraints,
merging and reading back the complete list of labeled choices.
-/

namespace DSA.Machine.SweepTape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Parameters.Trial

abbrev Payload := List Bound × List Bundle
abbrev Request := ℕ × Payload

abbrev payloadCode := encProd (encList boundCode) (encList bundleCode)
abbrev requestCode := encProd encNat payloadCode

def requestDecoder : Decoder requestCode :=
  Decoder.nat.pair ((Decoder.unary.pair Decoder.rat).list.pair bundleDecoder.list)

def accuracy (w : Tape) := (requestDecoder.decode w).1

def dispatch (p : ℕ × Payload) : Tape := answerCode (evaluate ((p.1,p.2.1),p.2.2))

def machine (w : Tape) :=
  dispatch (Padding.pad searchExponent (accuracy w), (requestDecoder.decode w).2)

theorem dispatch_time :
    ComputableInPolyTime dispatch (encProd encUnary payloadCode) encBits := by
  have he : ComputableInPolyTime (fun p : ℕ × Payload => ((p.1,p.2.1),p.2.2))
      (encProd encUnary payloadCode) rawCode := by fun_prop
  exact (evaluate_time.comp he).of_enc_eq fun _ => rfl

theorem machine_time : EPTASCost accuracy machine := by
  have hd : ComputableInPolyTime accuracy encBits encNat := requestDecoder.computableInPolyTime.fst'
  exact Padding.generate (A := searchExponent) (by unfold searchExponent; omega) hd
    (dispatch_time.comp ((fst _ _).prod (requestDecoder.computableInPolyTime.snd'.comp (snd _ _))))

theorem machine_eq (d : ℕ) (p : Payload) :
    machine (requestCode (d,p)) = dispatch (Padding.pad searchExponent d,p) := by
  rw [machine,accuracy,requestDecoder.decode_enc]

theorem width_bound {a d k c : ℕ} (hk : k ≤ single a d) (hc : c ≤ k^2 + 1) :
    c^k ≤ Padding.pad (2*a+2) d := by
  let S := single a d
  have h : k ≤ S := hk
  have hbase : c ≤ 2 ^ (2*S) := by
    calc
      _ ≤ (k+1)^2 := hc.trans (by nlinarith)
      _ ≤ (2^S)^2 := Nat.pow_le_pow_left ((Nat.succ_le_succ h).trans Nat.lt_two_pow_self) _
      _ = _ := by rw [mul_comm 2 S,pow_mul]
  have hex : 2*S*k ≤ single (2*a+2) d := by
    rw [show 2*a+2 = (a+1)+(a+1) by omega,single_add]
    exact Nat.mul_le_mul (single_double _ _) ((show k ≤ 2*S by omega).trans (single_double _ _))
  refine (Nat.pow_le_pow_left hbase _).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) hex

variable {ι : Type} [Fintype ι] {X : Instance ι} {ε H : ℚ}
    {T : Parameters.Trial X (Sweep.D ε) H} {P : Sweep.Trial ι}

theorem padding_bound (hε : 0 < ε) (h : T.Prepared P) :
    (P.cap+1)^(activeBound (Sweep.D ε)) ≤ Padding.pad searchExponent (Rounding.accuracy ε) := by
  rw [h.choices]
  have hk : activeBound (Sweep.D ε) ≤ single (1802240000 + 1) (Rounding.accuracy ε) :=
    (Nat.mul_le_mul_left 2 (Parameters.tiny_single (Rounding.accuracy_pos hε))).trans
      (single_double _ _)
  exact width_bound hk (arity_le T.large)

def payload (P : Sweep.Trial ι) : Payload :=
  (bounds P.layout,(List.finRange P.n).map (bundle P.objects P.layout P.cap))

def trialWord (ε : ℚ) (P : Sweep.Trial ι) : Tape :=
  requestCode (Rounding.accuracy ε,payload P)

omit [Fintype ι] in
theorem trial_parameter (ε : ℚ) (P : Sweep.Trial ι) :
    accuracy (trialWord ε P) = Rounding.accuracy ε := by
  rw [accuracy,trialWord,requestDecoder.decode_enc]

theorem final_table {n m : ℕ} (X : Instance (Fin n)) (G : Sweep.Layout (Fin n) m) (cap : ℕ)
    (ids : List (Fin n)) :
    Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
      cap (X.arrivals ids).reverse [] =
      (Sweep.assign X (G.rules X) cap ids).toList := by
  have ht := Sweep.table_size (Sweep.starts_local X (G.rules X) cap)
    (X.arrivals ids).reverse []
  simp [Sweep.frontier] at ht
  unfold Sweep.assign
  generalize Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
    cap (X.arrivals ids).reverse [] = l at ht ⊢
  cases l with
  | nil => rfl
  | cons a l =>
    have he : l = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at ht; omega)
    rw [he]
    rfl

omit [Fintype ι] in
def result (P : Sweep.Trial ι) : Output :=
  ((Sweep.assign P.objects (P.layout.rules P.objects) P.cap (List.finRange P.n)).map
    (fun x => (P.objects.arrivals (List.finRange P.n)).reverse.map fun i => (i.val,x i))).toList

/-- Exact output, with one list on acceptance (the empty list when there
are no objects) and zero lists on rejection. -/
theorem trial_eq (hε : 0 < ε) (h : T.Prepared P) :
    machine (trialWord ε P) = answerCode (result P) := by
  rw [trialWord,machine_eq]
  change answerCode (evaluate (raw P.objects P.layout P.cap
    (Padding.pad searchExponent (Rounding.accuracy ε)) (List.finRange P.n))) = _
  rw [evaluate, compile_eq,
    run_eq P.objects P.layout P.cap (List.nodup_finRange _) h.live (padding_bound hε h),
    final_table, result]
  cases Sweep.assign P.objects (P.layout.rules P.objects) P.cap (List.finRange P.n) with
  | none => rfl
  | some x => simp [addresses_witness]

theorem trial_accepts (hε : 0 < ε) (h : T.Prepared P) :
    machine (trialWord ε P) ≠ answerCode [] ↔
      ∃ x, P.layout.Admissible P.objects P.cap x := by
  rw [trial_eq hε h,ne_eq,answerCode.injective.eq_iff,result,
    ← P.layout.search_iff P.objects P.cap (List.nodup_finRange _) List.mem_finRange]
  cases Sweep.assign P.objects (P.layout.rules P.objects) P.cap (List.finRange P.n) <;> simp

/-- For integration with the original input encoder. The record producer
may read the same generated padding as the sweep. -/
theorem with_preparation {prepare : ℕ × Tape → Payload}
    (hp : ComputableInPolyTime prepare (encProd encUnary encBits) payloadCode) :
    EPTASCost parameter (fun w => let s := Padding.pad searchExponent (precisionOf w)
      dispatch (s, prepare (s,w))) :=
  parameter_padding (A := searchExponent) (by unfold searchExponent; omega)
    (dispatch_time.comp ((fst _ _).prod hp))

end DSA.Machine.SweepTape
