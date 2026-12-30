/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
import all CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Tactic.PolyTime

public section

namespace Cslib.PCP

open Turing.MultiTapeTM Probability ComputableInPolyTime Polynomial
open scoped Polynomial

namespace BinaryEvaluationInput
attribute [local fun_prop] polyTime_residue

/-- Compute the product of the point-minus-root factors once for the supplied tape.
The empty root list gives the residue of one. -/
def rootFactor (p : BinaryEvaluationInput) : List Bool :=
  p.roots.foldl (productStep p) (p.residue [true])

/-- The vanishing factor has the field width. -/
theorem length_rootFactor (p : BinaryEvaluationInput) :
    p.rootFactor.length = p.modulusTail.length := by
  unfold rootFactor
  apply List.foldlRecOn (motive := fun word : List Bool => word.length = p.modulusTail.length)
  · exact length_modBits _ _
  · intros
    apply length_productStep
    assumption

/-- Computing the factor takes polynomial time in the supplied tape and root list. -/
@[local fun_prop] theorem computableInPolyTime_rootFactor :
    ComputableInPolyTime rootFactor enc encBits := by
  unfold rootFactor
  have hinit : ComputableInPolyTime (fun p : BinaryEvaluationInput => p.residue [true])
      enc encBits :=
    polyTime_residue.comp (ComputableInPolyTime.id'.prod (const [true]))
  have hstep : ComputableInPolyTime
      (fun t : (BinaryEvaluationInput × List Bool) × List Bool => productStep t.1.1 t.1.2 t.2)
      (encProd (encProd enc encBits) encBits) encBits := by
    unfold productStep
    fun_prop
  refine foldlWith_inv .id' (by fun_prop) hinit hstep
    (fun p acc => acc.length = p.modulusTail.length)
    (fun _ => length_modBits _ _) (fun p _ root _ hacc => length_productStep p hacc root)
    (size := fun p => (enc p).length) PolyBounded.self ?_
  intro p acc hacc
  have h := enc_modulusTail_length_le p
  enc_len [hacc] at h ⊢

/-- Test the product using a precomputed value of the vanishing polynomial. -/
def productDecisionWithFactor (tail factor word quotient : List Bool) : Bool :=
  modBits (tail ++ [true]) word == modMulBits (tail ++ [true]) factor quotient

/-- The prepared product test takes polynomial time in the four supplied words. -/
@[fun_prop]
theorem computableInPolyTime_productDecisionWithFactor {I : Type} {input : I ↪ List Bool}
    {tail factor word quotient : I → List Bool}
    (htail : ComputableInPolyTime tail input encBits)
    (hfactor : ComputableInPolyTime factor input encBits)
    (hword : ComputableInPolyTime word input encBits)
    (hquotient : ComputableInPolyTime quotient input encBits) :
    ComputableInPolyTime (fun x => productDecisionWithFactor (tail x) (factor x) (word x)
      (quotient x)) input encBool := by
  realize_ppt [productDecisionWithFactor]

/-- Compare the two supplied words using the vanishing polynomial at the tape's point.
The oracle reader supplies words already truncated to the modulus width. -/
def productDecision (p : BinaryEvaluationInput) (word quotient : List Bool) : Bool :=
  productDecisionWithFactor p.modulusTail p.rootFactor word quotient

/-- After computing the factor from the tape, a product decision uses one modular
multiplication of the quotient reply and one modular reduction of the comparison reply. -/
theorem productDecision_eq_rootFactor (p : BinaryEvaluationInput) (word quotient : List Bool) :
    p.productDecision word quotient =
      productDecisionWithFactor p.modulusTail p.rootFactor word quotient := by
  rw [productDecision]

/-- The pinned verifier starts the fold at the quotient. Factoring it out
leaves one multiplication per reply after specializing to the tape. -/
private theorem product_eq_factor (p : BinaryEvaluationInput) (q : List Bool) :
    product p q = modMulBits (p.modulusTail ++ [true]) p.rootFactor q := by
  let g := polyOfBits (p.modulusTail ++ [true])
  let n := p.modulusTail.length
  let value := AdjoinRoot.mk g ∘ polyOfBits
  let point : AdjoinRoot g := decodeBinaryEvaluationPoint g p.width p.tape
  have hresidue (bits : List Bool) : value (p.residue bits) = value bits :=
    mk_polyOfBits_modBits _ _
  have hpoint : value p.address = point := p.mk_polyOfBits_address
  have hfactor (root : List Bool) :
      value (p.address.zipWith xor (p.residue root)) = point - value root := by
    have hlen : p.address.length = (p.residue root).length :=
      p.length_address.trans (length_modBits _ _).symm
    change AdjoinRoot.mk g (polyOfBits _) = _
    rw [polyOfBits_zipWith_xor hlen, ← CharTwo.sub_eq_add, map_sub]
    exact congrArg₂ (· - ·) hpoint (hresidue root)
  have hfold (roots : List (List Bool)) (acc : List Bool) (hacc : acc.length = n) :
      let result := roots.foldl (productStep p) acc
      result.length = n ∧
        value result = ((roots.map fun root => point - value root).prod) * value acc := by
    induction roots generalizing acc with
    | nil => simp [hacc]
    | cons root roots ih =>
      obtain ⟨hlen, hp⟩ := ih _ (length_productStep p hacc root)
      refine ⟨hlen, ?_⟩
      rw [List.foldl_cons, hp, List.map_cons, List.prod_cons]
      have hstep : value (productStep p acc root) = value acc * (point - value root) := by
        have hm := (modMulBits_spec p.modulusTail acc
          (p.address.zipWith xor (p.residue root)) hacc).2.2
        rw [map_mul] at hm
        exact hm.trans (congrArg (value acc * ·) (hfactor root))
      rw [hstep]
      ac_rfl
  obtain ⟨hl, hm⟩ := hfold p.roots (p.residue q) (length_modBits _ _)
  obtain ⟨hf, hp⟩ := hfold p.roots (p.residue [true]) (length_modBits _ _)
  have hone : value (p.residue [true]) = 1 := by
    rw [hresidue]
    change AdjoinRoot.mk g (polyOfBits [true]) = 1
    simp [polyOfBits_cons, polyOfBits_nil]
  rw [hone, mul_one] at hp
  change value p.rootFactor = _ at hp
  obtain ⟨_, hr, hr'⟩ := modMulBits_spec p.modulusTail p.rootFactor q hf
  rw [map_mul] at hr'
  have he : value (modMulBits (p.modulusTail ++ [true]) p.rootFactor q) =
      value p.rootFactor * value q := hr'
  rw [hresidue, ← hp, ← he] at hm
  rw [product]
  apply (BinaryField.fieldOfBits_eq_iff_of_length (BinaryField.modulusBasis p.modulusTail)
    hl hr).mp
  rw [BinaryField.fieldOfBits_modulusBasis_of_length_le _ _ hl.le,
    BinaryField.fieldOfBits_modulusBasis_of_length_le _ _ hr.le]
  exact hm

/-- With fixed replies, the product check runs the Boolean comparison on the two reply
prefixes. The law holds for arbitrary modulus, root and reply words. -/
theorem run_productCheck_eq_pure {Op : Type} (wordChannel quotientChannel : Op)
    (p : BinaryEvaluationInput) (reply : Op × List Bool → List Bool) :
    (p.productCheck wordChannel quotientChannel).run (fun q => pure (reply q)) =
      pure (p.productDecision ((reply (wordChannel, p.address)).take p.modulusTail.length)
        ((reply (quotientChannel, p.address)).take p.modulusTail.length)) := by
  simp only [productCheck, readSymbols, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind, product_eq_factor, productDecision,
    productDecisionWithFactor, residue]

end BinaryEvaluationInput

/-- Any calls beyond those of the quotient verifier read the two symbols at the fixed point. -/
theorem BinaryEvaluationInput.queriesSatisfy_checkVanishing {Op : Type}
    (p : BinaryEvaluationInput) (wordChannel quotientChannel : Op)
    {quotient : FunctionOracleComp Op Bool} {allowed : Op × List Bool → Prop}
    (hquotient : quotient.QueriesSatisfy allowed)
    (hword : allowed (wordChannel, p.address)) (hpoint : allowed (quotientChannel, p.address)) :
    (p.checkVanishing wordChannel quotientChannel quotient).QueriesSatisfy allowed := by
  refine hquotient.bind fun answer => ?_
  cases answer
  · exact OracleComp.QueriesSatisfy.pure _
  · change (p.productCheck wordChannel quotientChannel).QueriesSatisfy allowed
    simp only [productCheck, OracleComp.queriesSatisfy_map_iff]
    unfold readSymbols
    refine OracleComp.QueriesSatisfy.bind
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hword))
      fun _ => OracleComp.QueriesSatisfy.bind
        ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hpoint))
        fun _ => OracleComp.QueriesSatisfy.pure _

/-- When the quotient check returns a fixed verdict, the vanishing check combines it
with the product decision computed from the two reply prefixes. -/
theorem BinaryEvaluationInput.run_checkVanishing_eq_pure {Op : Type}
    (p : BinaryEvaluationInput) (wordChannel quotientChannel : Op)
    (quotient : FunctionOracleComp Op Bool) (reply : Op × List Bool → List Bool)
    (acceptsQuotient : Bool) (hquotient : quotient.run (fun q => pure (reply q)) =
      pure acceptsQuotient) :
    (p.checkVanishing wordChannel quotientChannel quotient).run (fun q => pure (reply q)) =
      pure (acceptsQuotient &&
        p.productDecision ((reply (wordChannel, p.address)).take p.modulusTail.length)
          ((reply (quotientChannel, p.address)).take p.modulusTail.length)) := by
  simp only [checkVanishing, ProbOracleComp.run_bind, hquotient, pure_bind]
  cases acceptsQuotient
  · rfl
  · exact p.run_productCheck_eq_pure wordChannel quotientChannel reply

/-- Truncating replies at the modulus width preserves the vanishing check whenever it
preserves the supplied quotient verifier. -/
theorem BinaryEvaluationInput.run_checkVanishing_take {Op : Type}
    (p : BinaryEvaluationInput) (wordChannel quotientChannel : Op)
    (quotient : FunctionOracleComp Op Bool) (reply : Op × List Bool → List Bool)
    (hquotient : quotient.run (fun q => pure ((reply q).take p.modulusTail.length)) =
      quotient.run (fun q => pure (reply q))) :
    (p.checkVanishing wordChannel quotientChannel quotient).run
      (fun q => pure ((reply q).take p.modulusTail.length)) =
    (p.checkVanishing wordChannel quotientChannel quotient).run (fun q => pure (reply q)) := by
  simp only [checkVanishing, ProbOracleComp.run_bind, hquotient]
  congr 1
  funext accepts
  cases accepts
  · rfl
  · simp only [ite_true, run_productCheck_eq_pure, List.take_take, min_self]

end Cslib.PCP
