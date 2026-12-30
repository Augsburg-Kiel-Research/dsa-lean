/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQueueCost
public import DSA.Hardness.WireSH
public import DSA.Hardness.SourcePCP

@[expose] public section

namespace DSA.Hardness.Wire.QueueSearch
open Machine Turing.MultiTapeTM ComputableInPolyTime

open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity

/-!
## A lower bound for polynomially many queue trials

The SAT reduction writes both the binary instance and a unary copy
of its accuracy denominator. A single call to the padded search
therefore suffices for a quasipolynomial-time decision on SAT.
-/

theorem input_time {f : CNF ℕ → CNF ℕ} (C : ℕ)
    (hf : ComputableInPolyTime f encCNF encCNF) :
    ComputableInPolyTime (fun φ => input (reduce f C φ)) encCNF encBits := by
  have t := (poly_accuracy C poly_inputSize).prod (poly_reduce C hf)
  exact t.of_enc_eq fun _ => rfl

def accept (w : Tape × Tape) := Decoder.bool.decode w.2

theorem accept_time : ComputableInPolyTime accept (encProd encBits encBits) encBool :=
  Decoder.bool.computableInPolyTime.comp (snd encBits encBits)

theorem impossible {N D : ℕ → ℕ} {call : Query → ℕ → Tape} {ok : Query → Tape → Bool}
    (hyp : NoQP) (hN : ComputableInPolyTime N encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hc : ComputableInPolyTime (Function.uncurry call) (encProd encQuery encUnary) encBits)
    (ho : ComputableInPolyTime (Function.uncurry ok) (encProd encQuery encBits) encBool)
    (bound : ∀ x : Query, Valid x → ∀ M, 0 < M → M ≤ N x.1 → Batch.Fast.param (call x M) ≤ D x.1)
    (sep : Separates {x | sweep N call ok x = true}) : False := by
  obtain ⟨f,L,p,h⟩ := arithmetic_source
  let C := multiplier L p beta
  obtain ⟨u,k,time,rate⟩ := limit_exp hD (solve_time hN hD hc ho)
  have he (φ : CNF ℕ) : φ ∈ SAT ↔
      accept (input (reduce f C φ),solve N D call ok (input (reduce f C φ))) = true := by
    obtain ⟨valid,iff,_⟩ := reduction h sep φ
    let x := reduce f C φ
    change φ ∈ SAT ↔ Decoder.bool.decode (solve N D call ok (input x)) = true
    rw [solve_input bound (show Valid x from valid),Decoder.bool.decode_enc]
    exact iff
  have sat := Bit.qp_denom (C := C) (μ := inputSize)
    (input_time C h.time) time accept_time he (fun φ => param_input _)
    poly_inputSize (Nat.cast_nonneg k) rate
  obtain ⟨α,e,A,np,hard⟩ := hyp
  obtain ⟨r,hr,mem⟩ := CookLevin.SAT_npHard e A np
  exact hard (Bit.qp_reduction hr mem sat)

end DSA.Hardness.Wire.QueueSearch
