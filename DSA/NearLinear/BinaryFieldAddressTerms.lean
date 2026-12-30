/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- Adapted for this project from CSLib Frontier 80378d1d on Lean 4.37.0.

public import CslibFrontier.Computability.PolyTime.BinaryFieldAddressTerms
public import DSA.NearLinear.BinaryFieldPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Tactic.PolyTime

/-!
# Specializing and collecting binary field terms
-/

public section

namespace Cslib.BinaryField

open BitString Turing.MultiTapeTM ComputableInPolyTime

private def indicatorCoefficients (tail : List Bool) (nodes : List (List Bool))
    (index : ℕ) : List (List Bool) :=
  interpolateWords tail nodes ((List.range nodes.length).map fun i =>
    if index == i then [true] else [])

/-- Each indicator term is a power of the designated variable, of degree below the node count. -/
theorem factors_of_mem_indicatorTerms {tail : List Bool} {nodes : List (List Bool)}
    {slot index : ℕ} {term : PolynomialTerm}
    (hterm : term ∈ indicatorTerms tail nodes slot index) :
    ∃ degree < nodes.length, term.factors = List.replicate degree slot := by
  simpa only [length_interpolateWords] using
    PolynomialTerm.factors_of_mem_ofCoefficients hterm

/-- Evaluate each address indicator at `point` and multiply its scalar into the corresponding
slice. The output has the factor lists of the slices, with no factors from the indicators. -/
def addressedTermsAt (tail : List Bool) (nodes : List (List Bool)) (point : List Bool)
    (slices : List (List PolynomialTerm)) : List PolynomialTerm :=
  let table := powerMulTable (tail ++ [true])
  (List.range nodes.length).flatMap fun i =>
    let weight := evalCoefficientWords tail (indicatorCoefficients tail nodes i) point
    mulTerms table [⟨weight, []⟩] (slices.getD i [])

/-- Specialization leaves every factor list unchanged from its source slice. -/
theorem exists_slice_of_mem_addressedTermsAt {tail point : List Bool}
    {nodes : List (List Bool)} {slices : List (List PolynomialTerm)} {term : PolynomialTerm}
    (hterm : term ∈ addressedTermsAt tail nodes point slices) :
    ∃ i < nodes.length, ∃ source ∈ slices.getD i [], term.factors = source.factors := by
  simp only [addressedTermsAt, mulTerms, List.mem_flatMap, List.mem_range,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
    List.nil_append] at hterm
  obtain ⟨i, hi, source, hsource, rfl⟩ := hterm
  exact ⟨i, hi, source, hsource, rfl⟩

/-- Evaluating the specialized list gives the original evaluation when the address variable
decodes to the fixed point. This equality also holds for slices that use the address. -/
theorem eval_addressedTermsAt (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool))
    (address : ℕ) (point : List Bool) (slices : List (List PolynomialTerm))
    (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hx : x address = fieldOfBits (modulusBasis tail) point) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (addressedTermsAt tail nodes point slices)) =
      MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
        (addressedTerms tail nodes address slices)) := by
  rw [addressedTermsAt, addressedTerms, polynomialOfTerms_flatMap, polynomialOfTerms_flatMap,
    map_list_sum, map_list_sum]
  simp only [List.map_map, Function.comp_def, map_mul,
    polynomialOfTerms_mulTerms (isMulTable_modulusBasis tail)]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  rw [polynomialOfTerms_indicatorTerms, MvPolynomial.eval_toMvPolynomial, hx]
  simp only [polynomialOfTerms_eq_sum, List.map_singleton, List.sum_singleton, List.map_nil,
    List.prod_nil, mul_one, MvPolynomial.eval_C, fieldOfBits_evalCoefficientWords]
  rfl

/-- The specialized address assembly takes polynomial time in the framed inputs. -/
@[fun_prop]
theorem computableInPolyTime_addressedTermsAt {I : Type} {enc : I ↪ List Bool}
    {tail point : I → List Bool} {nodes : I → List (List Bool)}
    {slices : I → List (List PolynomialTerm)}
    (htail : ComputableInPolyTime tail enc encBits)
    (hnodes : ComputableInPolyTime nodes enc (encList encBits))
    (hpoint : ComputableInPolyTime point enc encBits)
    (hslices : ComputableInPolyTime slices enc (encList (encList PolynomialTerm.enc))) :
    ComputableInPolyTime (fun a => addressedTermsAt (tail a) (nodes a) (point a) (slices a))
      enc (encList PolynomialTerm.enc) := by
  let params := encProd (encProd encBits (encList encBits))
    (encProd encBits (encList (encList PolynomialTerm.enc)))
  have := @PolynomialTerm.enc_mk_polyTime
  refine flatMapWith (encP := params) (encA := encUnary)
    (f := fun (((tail, nodes), (point, slices)), i) =>
      mulTerms (powerMulTable (tail ++ [true]))
        [⟨evalCoefficientWords tail (indicatorCoefficients tail nodes i) point, []⟩]
        (slices.getD i []))
    (par := fun a => ((tail a, nodes a), (point a, slices a)))
    (list := fun a => List.range (nodes a).length) ?_ ?_ (by polytime)
  · polytime [params, indicatorCoefficients]
  · exact (htail.prod hnodes).prod (hpoint.prod hslices)

/-- Sum the coefficients of terms with identical ordered factor lists. Each distinct list
occurs once in the output, with a coefficient padded to the supplied width. -/
def collectTerms (width : ℕ) (terms : List PolynomialTerm) : List PolynomialTerm :=
  (terms.map PolynomialTerm.factors).dedup.map fun factors =>
    ⟨listXor width ((terms.filter fun term => term.factors == factors).map
      PolynomialTerm.coefficient), factors⟩

/-- All collected coefficients have the output width. The collected factor lists are distinct
and come from the input. -/
theorem collectTerms_spec (width : ℕ) (terms : List PolynomialTerm) :
    ((collectTerms width terms).map PolynomialTerm.factors).Nodup ∧
      ∀ term ∈ collectTerms width terms, term.coefficient.length = width ∧
        ∃ source ∈ terms, term.factors = source.factors := by
  constructor
  · rw [collectTerms, List.map_map]
    change (List.map id (terms.map PolynomialTerm.factors).dedup).Nodup
    rw [List.map_id_fun]
    exact List.nodup_dedup _
  · intro term hterm
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hterm
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hkey)
    exact ⟨length_listXor _ _, source, hsource, rfl⟩

private theorem sum_filter_factor_eq {R : Type*} [AddCommMonoid R]
    (terms : List PolynomialTerm) (f : PolynomialTerm → R) (factors : List ℕ) :
    ((terms.filter (fun term => term.factors == factors)).map f).sum =
      ∑ i ∈ (Finset.univ : Finset (Fin terms.length)).filter
        (fun i => terms[i].factors = factors), f terms[i] := by
  rw [Finset.sum_filter, List.sum_map_filter]
  simp only [beq_iff_eq]
  exact (Fin.sum_univ_fun_getElem _ _).symm

/-- Collecting identical factor lists preserves the decoded polynomial. -/
theorem polynomialOfTerms_collectTerms {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Module.Basis (Fin n) (ZMod 2) F) (terms : List PolynomialTerm) :
    polynomialOfTerms B (collectTerms n terms) = polynomialOfTerms B terms := by
  let factors := terms.map PolynomialTerm.factors
  let contribution := fun term : PolynomialTerm =>
    MvPolynomial.C (fieldOfBits B term.coefficient) *
      (term.factors.map (MvPolynomial.X : ℕ → MvPolynomial ℕ F)).prod
  rw [polynomialOfTerms_eq_sum B terms]
  change polynomialOfTerms B (collectTerms n terms) = (terms.map contribution).sum
  rw [collectTerms, polynomialOfTerms_eq_sum, List.map_map,
    ← List.sum_toFinset _ (List.nodup_dedup factors), ← Fin.sum_univ_fun_getElem]
  have hm (i : Fin terms.length) : terms[i].factors ∈ factors.dedup.toFinset := by
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr
      (List.mem_map_of_mem (List.getElem_mem i.isLt)))
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (g := fun i : Fin terms.length => terms[i].factors) (fun i _ => hm i)
    (fun i : Fin terms.length => contribution terms[i]))
  refine Finset.sum_congr rfl fun key _ => ?_
  simp only [Function.comp_apply, fieldOfBits_listXor, List.map_map, map_list_sum,
    ← List.sum_map_mul_right]
  rw [← sum_filter_factor_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term hterm
  have heq : term.factors = key := beq_iff_eq.mp (List.mem_filter.mp hterm).2
  simp only [contribution, heq]

/-- Collecting factors is polynomial-time in the framed term list and the unary field width. -/
@[fun_prop]
theorem computableInPolyTime_collectTerms {I : Type} {enc : I ↪ List Bool}
    {width : I → ℕ} {terms : I → List PolynomialTerm}
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hterms : ComputableInPolyTime terms enc (encList PolynomialTerm.enc)) :
    ComputableInPolyTime (fun a => collectTerms (width a) (terms a))
      enc (encList PolynomialTerm.enc) := by
  let params := encProd encUnary (encList PolynomialTerm.enc)
  let key := encList encNat
  let input := encProd params key
  have hkeys : ComputableInPolyTime (fun a => (terms a).map PolynomialTerm.factors)
      enc (encList key) :=
    (map (PolynomialTerm.enc_factors_polyTime id')).comp hterms
  unfold collectTerms
  refine mapWith (encP := params) (encA := key) (encB := PolynomialTerm.enc)
    (f := fun p : (ℕ × List PolynomialTerm) × List ℕ =>
      ⟨listXor p.1.1 ((p.1.2.filter fun term => term.factors == p.2).map
        PolynomialTerm.coefficient), p.2⟩)
    (par := fun a => (width a, terms a)) ?_ (hwidth.prod hterms) (dedup hkeys)
  have htest : ComputableInPolyTime
      (fun p : ((ℕ × List PolynomialTerm) × List ℕ) × PolynomialTerm =>
        p.2.factors == p.1.2)
      (encProd input PolynomialTerm.enc) encBool := by
    have heq := decide_eq'
      (PolynomialTerm.enc_factors_polyTime (snd input PolynomialTerm.enc))
      ((snd params key).comp (fst input PolynomialTerm.enc))
    exact heq.of_enc_eq fun _ => by simp only [beq_eq_decide, Function.comp_apply]
  have hfilter : ComputableInPolyTime
      (fun p : (ℕ × List PolynomialTerm) × List ℕ =>
        p.1.2.filter fun term => term.factors == p.2)
      input (encList PolynomialTerm.enc) :=
    filterWithInput ((snd encUnary (encList PolynomialTerm.enc)).comp (fst params key)) htest
  exact PolynomialTerm.enc_mk_polyTime
    (bitsXorWithInput ((fst encUnary (encList PolynomialTerm.enc)).comp (fst params key))
      ((map (PolynomialTerm.enc_coefficient_polyTime id')).comp hfilter))
    (snd params key)

end Cslib.BinaryField
