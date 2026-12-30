/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SourceSAT
public import DSA.Hardness.ClauseTime
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.ProdSigma

@[expose] public section

/-!
# Width-three inputs measured by their distinct variables

Discard tautologies and repeated clauses before the gap reduction.
For v distinct variables there are at most (2v + 1)³ different ordered
clauses of width at most three, including the empty clause. Counting
occurring names allows arbitrary binary variable identifiers.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def taut (c : Clause ℕ) : Bool :=
  c.any (fun l => decide ((l.1,!l.2) ∈ c))

def narrow (φ : CNF ℕ) : Bool :=
  φ.all (fun c => decide (c.length ≤ 3))

/-- The empty clause alone rejects inputs outside the width promise. -/
def vNorm (φ : CNF ℕ) : CNF ℕ :=
  if narrow φ then (φ.filter (fun c => !taut c)).dedup else [[]]

@[fun_prop]
theorem poly_numVars : ComputableInPolyTime (fun φ : CNF ℕ => φ.numVars) encCNF encUnary :=
  CNF.computableInPolyTime_numVars encNat

@[fun_prop]
theorem poly_vNorm : ComputableInPolyTime vNorm encCNF encCNF := by
  unfold encCNF
  polytime [vNorm,narrow,taut]

theorem narrow_iff (φ : CNF ℕ) : narrow φ = true ↔ Width φ := by
  simp [narrow,Width,List.all_eq_true]

private theorem taut_true {c : Clause ℕ} (ht : taut c = true) (σ : ℕ → Bool) :
    c.eval σ = true := by
  obtain ⟨⟨v,b⟩,h₁,h₂⟩ := List.any_eq_true.mp ht
  change decide ((v,!b) ∈ c) = true at h₂
  rw [Clause.eval_eq_true_iff]
  by_cases h : σ v = b
  · exact ⟨(v,b),h₁,h⟩
  · exact ⟨(v,!b),of_decide_eq_true h₂,by cases b <;> cases hv : σ v <;> simp_all⟩

theorem vNorm_sat (φ : CNF ℕ) : φ ∈ KSAT 3 ↔ vNorm φ ∈ SAT := by
  change Width φ ∧ φ.Satisfiable ↔ (vNorm φ).Satisfiable
  rw [vNorm]
  split
  · rename_i h
    rw [and_iff_right ((narrow_iff _).mp h)]
    constructor
    · rintro ⟨σ,hσ⟩
      refine ⟨σ,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
      intro c hc
      exact (CNF.eval_eq_true_iff _ _).mp hσ c (List.mem_filter.mp (List.mem_dedup.mp hc)).1
    · rintro ⟨σ,hσ⟩
      refine ⟨σ,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
      intro c hc
      by_cases ht : taut c = true
      · exact taut_true ht σ
      · exact (CNF.eval_eq_true_iff _ _).mp hσ c
          (List.mem_dedup.mpr (List.mem_filter.mpr ⟨hc,by simp [ht]⟩))
  · rename_i h
    refine iff_of_false (fun hw => h ((narrow_iff _).mpr hw.1)) ?_
    rintro ⟨σ,hσ⟩
    cases hσ

theorem vNorm_width (φ : CNF ℕ) : Width (vNorm φ) := by
  unfold vNorm
  split
  · rename_i h
    intro c hc
    exact (narrow_iff φ).mp h c (List.mem_filter.mp (List.mem_dedup.mp hc)).1
  · simp [Width]

private def choices (φ : CNF ℕ) : CNF ℕ :=
  [] :: (φ.distinctVars.map (fun v => [(v,true)]) ++
    φ.distinctVars.map (fun v => [(v,false)]))

private theorem singleton_choice {φ : CNF ℕ} {c : Clause ℕ} (hc : c ∈ φ)
    {l : Literal ℕ} (hl : l ∈ c) : [l] ∈ choices φ := by
  obtain ⟨v,b⟩ := l
  have hv : v ∈ φ.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,hc,_,hl⟩)
  cases b
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hv))
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hv))

private def possible (φ : CNF ℕ) : CNF ℕ :=
  let L := choices φ
  (L ×ˢ (L ×ˢ L)).map fun z => z.1 ++ z.2.1 ++ z.2.2

private theorem three_choices {φ : CNF ℕ} {x y z : Clause ℕ}
    (hx : x ∈ choices φ) (hy : y ∈ choices φ) (hz : z ∈ choices φ) :
    x ++ y ++ z ∈ possible φ :=
  List.mem_map.mpr ⟨(x,y,z),List.mem_product.mpr ⟨hx,List.mem_product.mpr ⟨hy,hz⟩⟩,rfl⟩

private theorem among_possible {φ : CNF ℕ} (hw : Width φ) : φ ⊆ possible φ := by
  intro c hc
  have h := hw c hc
  have e : [] ∈ choices φ := List.mem_cons_self
  rcases c with _|⟨x,_|⟨y,_|⟨z,_|⟨u,d⟩⟩⟩⟩
  · exact three_choices e e e
  · exact three_choices (singleton_choice hc (l := x) (by simp)) e e
  · exact three_choices (singleton_choice hc (l := x) (by simp))
      (singleton_choice hc (l := y) (by simp)) e
  · exact three_choices (singleton_choice hc (l := x) (by simp))
      (singleton_choice hc (l := y) (by simp)) (singleton_choice hc (l := z) (by simp))
  · simp only [List.length_cons] at h
    omega

/-- Count ordered triples of optional signed literals. The estimate
also covers formulas with no variables or with no clauses. -/
theorem vNorm_length (φ : CNF ℕ) : (vNorm φ).length ≤ (2*φ.numVars + 1)^3 := by
  unfold vNorm
  split
  · rename_i h
    apply le_trans ((List.nodup_dedup _).length_le_of_subset (l₂ := possible φ) ?_)
    · simp only [possible,List.length_map,List.length_product,choices,List.length_cons,
        List.length_append,CNF.length_distinctVars]
      exact le_of_eq (by ring)
    · intro c hc
      exact among_possible ((narrow_iff _).mp h) (List.mem_filter.mp (List.mem_dedup.mp hc)).1
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem vNorm_size (φ : CNF ℕ) :
    inputSize (vNorm φ) ≤ 8*(max 2 φ.numVars + 1)^3 := by
  rw [inputSize_width (vNorm_width φ)]
  have scale : 8*(max 2 φ.numVars+1)^3 = (2*(max 2 φ.numVars+1))^3 := by ring
  rw [scale]
  refine max_le ?_ ((vNorm_length φ).trans (Nat.pow_le_pow_left (by omega) _))
  exact le_trans (by decide : 2 ≤ 2^3) (Nat.pow_le_pow_left (by omega) _)

end DSA.Hardness.Triples.ClauseInput
