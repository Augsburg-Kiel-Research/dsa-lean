/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireQueueCredit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace DSA.Hardness.Wire.QueueSearch
open Machine Turing.MultiTapeTM ComputableInPolyTime

/-!
## A single machine for the search over widths

The original accuracy denominator is also written in unary. It bounds
the loop length and the degree used to generate the common budget.
-/

abbrev inputCode := encProd encUnary encQuery

def parse : Decoder inputCode :=
  Decoder.unary.pair (Decoder.nat.pair (Decoder.nat.pair
    (Decoder.nat.pair (Decoder.nat.pair Decoder.nat)).list))

def input (x : Query) : Tape := inputCode (x.1,x)

def param (w : Tape) := (parse.decode w).1

@[simp] theorem param_input (x : Query) : param (input x) = x.1 := by
  simp only [param,input,parse.decode_enc]

variable (N D : ℕ → ℕ) (call : Query → ℕ → Tape) (ok : Query → Tape → Bool)

def dispatch (z : ℕ × Tape) : Tape :=
  let v := parse.decode z.2
  encBool ((List.range (N v.1)).any fun i => ok v.2 (bounded z.1 (call v.2 (i+1))))

def solve (w : Tape) : Tape :=
  dispatch N call ok (Batch.budget (D (param w)),w)

variable {N D call ok}

theorem dispatch_time (hN : ComputableInPolyTime N encUnary encUnary)
    (hc : ComputableInPolyTime (Function.uncurry call) (encProd encQuery encUnary) encBits)
    (ho : ComputableInPolyTime (Function.uncurry ok) (encProd encQuery encBits) encBool) :
    ComputableInPolyTime (dispatch N call ok) (encProd encUnary encBits) encBits := by
  let e := encProd encUnary encBits
  have v := parse.computableInPolyTime.comp (snd encUnary encBits)
  have x := v.snd'.comp (fst e encUnary)
  have w := hc.comp (x.prod (unary_succ.comp (snd e encUnary)))
  have a := ho.comp (x.prod (bounded_time (fst e encUnary).fst' w))
  have bt := anyWith a (id' (encIn := e)) (range.comp (hN.comp v.fst'))
  exact bt.of_enc_eq fun _ => rfl

theorem solve_time (hN : ComputableInPolyTime N encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hc : ComputableInPolyTime (Function.uncurry call) (encProd encQuery encUnary) encBits)
    (ho : ComputableInPolyTime (Function.uncurry ok) (encProd encQuery encBits) encBool) :
    Batch.Code.SingleCost (D ∘ param) (solve N D call ok) :=
  Batch.Code.Credit.generate (unary_to_binary.comp (hD.comp parse.computableInPolyTime.fst'))
    (dispatch_time hN hc ho)

theorem solve_input
    (bound : ∀ x : Query, Valid x → ∀ M, 0 < M → M ≤ N x.1 → Batch.Fast.param (call x M) ≤ D x.1)
    {x : Query} (hx : Valid x) :
    solve N D call ok (input x) = encBool (sweep N call ok x) := by
  have ev (i : ℕ) (hi : i < N x.1) :=
    congrArg (ok x) (bounded_eq (bound x hx _ (Nat.succ_pos i) hi))
  rw [solve,param_input]
  simp only [dispatch,input,parse.decode_enc,sweep]
  apply congrArg encBool
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,(ev i hi).symm.trans h⟩,
    fun ⟨i,hi,h⟩ => ⟨i,hi,(ev i hi).trans h⟩⟩

end DSA.Hardness.Wire.QueueSearch
