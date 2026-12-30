/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionTape
public import DSA.ReductionTapeUnary

/-!
# Integer reduction on the original binary tape

One machine constructs the integer instance. A second machine receives
the original tape together with the rational solution of the reduced
instance. Both compute the unary accuracy internally. The two polynomial
bounds include the costs of decoding, parameter generation, evaluation,
output and cleanup.
-/

@[expose] public section

namespace DSA.Reduction

open Machine Machine.SweepTape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def prepare (build : Construction) (p : ℕ × Tape) : Tape :=
  encList rowCode (build (p.1,decoder.decode p.2))

def answer (recover : Recovery) (p : ℕ × Tape × Tape) : Tape :=
  outputCode (recover ((p.1,decoder.decode p.2.1),Decoder.rat.list.decode p.2.2))

def buildTape (build : Construction) (w : Tape) :=
  prepare build (precisionOf w,w)

def recoverTape (recover : Recovery) (q : Tape × Tape) :=
  answer recover (precisionOf q.1,q)

variable {build : Construction} {recover : Recovery}

theorem prepare_time (h : ComputableInPolyTime build roundInputCode (encList rowCode)) :
    ComputableInPolyTime (prepare build) (encProd encUnary encBits) encBits :=
  (h.comp ((fst _ _).prod (decoder.computableInPolyTime.comp (snd _ _)))).of_enc_eq fun _ => rfl

theorem answer_time (h : ComputableInPolyTime recover recoveryCode outputCode) :
    ComputableInPolyTime (answer recover) (encProd encUnary (encProd encBits encBits)) encBits :=
  (h.comp (((fst _ _).prod (decoder.computableInPolyTime.comp (snd _ _).fst')).prod
    (Decoder.rat.list.computableInPolyTime.comp (snd _ _).snd'))).of_enc_eq fun _ => rfl

theorem buildTape_time (h : ComputableInPolyTime build roundInputCode (encList rowCode)) :
    PolynomialCost (buildTape build) encBits encBits parameter := by
  unfold buildTape
  rw [funext precision_eq]
  exact Unary.generate parameter_time (prepare_time h)

theorem recoverTape_time (h : ComputableInPolyTime recover recoveryCode outputCode) :
    PolynomialCost (recoverTape recover) (encProd encBits encBits) encBits (parameter ∘ Prod.fst) := by
  unfold recoverTape
  rw [funext precision_eq]
  exact Unary.generate (parameter_time.comp (fst _ _)) (answer_time h)

variable {n m : ℕ}

theorem buildTape_eq (build : Construction) (X : Instance (Fin n)) (ε : ℚ) :
    buildTape build (input ε X) = encList rowCode (build (request X ε)) := by
  rw [buildTape,precision_eq,parameter_input,prepare]
  simp only [input,decoder.decode_enc]
  rfl

theorem recoverTape_eq (recover : Recovery) (X : Instance (Fin n)) (ε : ℚ) (y : Fin m → ℚ) :
    recoverTape recover (input ε X,output y) = outputCode (recover (request X ε,List.ofFn y)) := by
  simp only [recoverTape,precision_eq,parameter_data,answer,input,output,outputCode,
    decoder.decode_enc,Decoder.decode_enc]
  rfl

/-- Raw binary input version of the reduction. Peak and class estimates
are stated with fixed numerical constants. The time bound for recovery
includes the bit length of the supplied packing. -/
def IntegerTapeReduction : Prop :=
  ∃ (f : Tape → Tape) (g : Tape × Tape → Tape),
    PolynomialCost f encBits encBits parameter ∧
    PolynomialCost g (encProd encBits encBits) encBits (parameter ∘ Prod.fst) ∧
    ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      ∃ (m : ℕ) (Z : Instance (Fin m)), 0 < m ∧ m ≤ n ∧
        f (input ε X) = encList rowCode (Machine.rows Z) ∧
        (∃ h : Fin m → ℕ, Z.Integral h ∧ ∀ i, 0 < h i) ∧
        Z.peak = ↑⌈Z.peak⌉₊ ∧
        (2*⌈Z.peak⌉₊).log2 ≤ 18350088194 * Rounding.accuracy ε * ((Rounding.accuracy ε).log2 + 1) ∧
        (Finset.univ.image Z.height).card ≤
          150323855360001 * Rounding.accuracy ε ^ 2 * ((Rounding.accuracy ε).log2 + 1) ∧
        ∀ (a : ℝ), 0 ≤ a → ∀ (y : Fin m → ℚ) (C : ℝ),
          Z.Approx a (fun i => (y i : ℝ)) C →
          ∃ (z : Fin n → ℚ) (B : ℝ), g (input ε X,output y) = output z ∧
            X.Approx (a * (1+ε)) (fun i => (z i : ℝ)) B

theorem on_tapes (h : IntegerReduction) : IntegerTapeReduction := by
  obtain ⟨build,recover,hb,hr,hs⟩ := h
  refine ⟨buildTape build,recoverTape recover,buildTape_time hb,recoverTape_time hr,?_⟩
  intro n hn X ε hε h1
  obtain ⟨m,Z,hm,hl,he,hi,hk,ht,hc,hy⟩ := hs X hε h1
  refine ⟨m,Z,hm,hl,?_,hi,hk,ht,hc,?_⟩
  · rw [buildTape_eq,he]
  · intro a ha y C h
    obtain ⟨z,B,hz,hz'⟩ := hy a ha y C h
    exact ⟨z,B,by rw [recoverTape_eq,hz]; rfl,hz'⟩

theorem tapes_from_compressor {g : TinySolver} (hg : TinySpec g)
    (ht : ComputableInPolyTime g tinyCode (encList blockCode)) (hm : NominalComparison) :
    IntegerTapeReduction :=
  on_tapes (from_compressor hg ht hm)

end DSA.Reduction
