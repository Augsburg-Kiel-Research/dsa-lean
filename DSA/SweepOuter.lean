/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepExpandTape
public import DSA.Finish

@[expose] public section

/-!
# Outer search and final output, including integral rounding

All guesses use the same padding generated from the encoded accuracy.
Each accepted guess supplies one list of rational bottoms. Taking the
first list implements the first successful trial.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def guesses (p : InputRows) :=
  List.range (Sweep.lastTrial p.2.2.length p.2.1 + 1)

def attempts (f : LocalSolver) (g : Compressor) (p : InputRows) :=
  (guesses p).flatMap fun i => once f g p (peak p.2.2 * Rounding.ratio p.2.1 ^ i)

def answer (f : LocalSolver) (g : Compressor) (p : InputRows) :=
  if p.2.2.length = 0 then [] else finish (p.2.2,(attempts f g p).headD [])

def padded (f : LocalSolver) (g : Compressor) (p : ℕ × Tape) : Tape :=
  outputCode (answer f g (p.1,degree p,(decoder.decode p.2).2))

def algorithm (f : LocalSolver) (g : Compressor) (w : Tape) :=
  padded f g (Padding.pad searchExponent (precisionOf w),w)

variable {f : LocalSolver} {g : Compressor}

section Cost

variable (hf : ComputableInPolyTime f localCode (encList boundCode))
    (hg : ComputableInPolyTime g dataCode packetCode)

theorem guesses_time : ComputableInPolyTime guesses inputRowsCode (encList encUnary) :=
  range.comp (unary_add' (unary_mul' (snd _ _).fst' (unary_add' (Boxing.log_time.comp
    (unary_to_binary.comp ((length_list rowCode).comp (snd _ _).snd'))) (const 1))) (const 1))

include hf hg in
theorem attempts_time : ComputableInPolyTime (attempts f g) inputRowsCode (encList outputCode) := by
  unfold attempts
  apply flatMapWithInput guesses_time
  have h : ComputableInPolyTime (fun q : InputRows × ℕ =>
      peak q.1.2.2 * Rounding.ratio q.1.2.1 ^ q.2) (encProd inputRowsCode encUnary) encRat :=
    rat_mul' (peak_time.comp (fst _ _).snd'.snd')
      (rat_pow' (ratio_time (fst _ _).snd'.fst') (snd _ _))
  have he := (once_time hf hg).comp ((fst inputRowsCode encUnary).prod h)
  exact he.of_enc_eq (fun _ => rfl)

include hf hg in
theorem answer_time : ComputableInPolyTime (answer f g) inputRowsCode outputCode :=
  ite_decide (decide_eq' ((length_list rowCode).comp (snd _ _).snd') (const 0))
    (const []) (finish_time.comp ((snd _ _).snd'.prod
      ((headD (encA := outputCode) (encL := encList outputCode) []).comp (attempts_time hf hg))))

include hf hg in
theorem padded_time : ComputableInPolyTime (padded f g) (encProd encUnary encBits) encBits :=
  ((answer_time hf hg).comp ((fst _ _).prod
    (degree_time.prod (decoder.computableInPolyTime.snd'.comp (snd _ _))))).of_enc_eq fun _ => rfl

include hf hg in
theorem algorithm_time : EPTASCost parameter (algorithm f g) :=
  parameter_padding (A := searchExponent) (by unfold searchExponent; omega) (padded_time hf hg)

end Cost

variable {n : ℕ} (X : Instance (Fin n)) {ε : ℚ}

def paddedRows (ε : ℚ) : InputRows :=
  (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,rows X)

theorem algorithm_input (f : LocalSolver) (g : Compressor) (ε : ℚ) :
    algorithm f g (input ε X) = outputCode (answer f g (paddedRows X ε)) := by
  rw [algorithm,padded,degree_input,precision_eq,parameter_input]
  simp only [input,decoder.decode_enc,paddedRows]

theorem first_flatMap {α β γ : Type} (ids : List α) (test : α → Option β) (out : β → γ) :
    (ids.flatMap fun i => ((test i).map out).toList).head? = (ids.findSome? test).map out := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    cases h : test i <;> simp [List.findSome?,h,ih]

theorem attempts_eq {trial : ℚ → Option (ℚ × (Fin n → ℚ))}
    (he : ∀ H, X.peak ≤ H → once f g (paddedRows X ε) H =
      ((trial H).map (fun v => List.ofFn v.2)).toList) :
    (attempts f g (paddedRows X ε)).head? =
      (Sweep.run X ε trial).map fun v => List.ofFn v.2 := by
  let D := Sweep.D ε
  let test := fun i => (trial (Sweep.guess X D i)).map fun v => (Sweep.guess X D i,v)
  let out := fun v : ℚ × ℚ × (Fin n → ℚ) => List.ofFn v.2.2
  have hb (i : ℕ) : X.peak ≤ Sweep.guess X D i := by
    simpa [Sweep.guess] using (Sweep.guess_mono X (D := D) (Nat.zero_le i))
  have hs : attempts f g (paddedRows X ε) =
      (guesses (paddedRows X ε)).flatMap fun i => ((test i).map out).toList := by
    unfold attempts
    apply congrArg (fun t => (guesses (paddedRows X ε)).flatMap t)
    funext i
    change once f g (paddedRows X ε) (peak (rows X) * Rounding.ratio D ^ i) = _
    rw [peak_eq,show X.peak * Rounding.ratio D ^ i = Sweep.guess X D i from rfl,he _ (hb i)]
    simp [test,out,Function.comp_def]
  rw [hs,first_flatMap,Sweep.run,Sweep.firstSuccess,Option.map_map]
  simp only [guesses,paddedRows,show (rows X).length = n by simp [rows],Fintype.card_fin]
  rfl

end DSA.Machine.SweepTape
