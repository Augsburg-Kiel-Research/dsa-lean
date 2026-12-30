/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.RandomizedRates
public import DSA.Hardness.VariableNorm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# The randomized 3-SAT size convention

Pad the deterministic source with one tautology per occurring variable.
This makes the clause count, and hence the clock parameter passed to the
reduction, exactly the number of variables plus the number of clauses.
On malformed width inputs the same size is obtained using empty clauses.
-/

namespace DSA.Hardness.Randomized
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

def size (φ : CNF ℕ) := max 2 (φ.numVars + φ.length)

abbrev satTime := Decides (KSAT 3) encCNF (fun φ => φ.numVars + φ.length)

open TimeTransfer Filter Asymptotics

private theorem padded_eq (e : ℕ → ℝ) :
    e =ᶠ[atTop] (fun n => e (max 2 n)) := by
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [max_eq_right hn]

theorem unpad_big {T : Time} {f : ℕ → ℝ}
    (h : Decides (KSAT 3) encCNF size T) (small : BigTime T f) :
    ∃ U, satTime U ∧ BigTime U f := by
  obtain ⟨e,he,k,hk⟩ := small
  exact ⟨fun n => T (max 2 n),h,_,he.congr' (padded_eq e) EventuallyEq.rfl,k,
    fun n => hk (max 2 n)⟩

theorem unpad_little {T : Time} {f : ℕ → ℝ}
    (h : Decides (KSAT 3) encCNF size T) (small : LittleTime T f) :
    ∃ U, satTime U ∧ LittleTime U f := by
  obtain ⟨e,he,k,hk⟩ := small
  exact ⟨fun n => T (max 2 n),h,_,he.congr' (padded_eq e) EventuallyEq.rfl,k,
    fun n => hk (max 2 n)⟩

def satInput (φ : CNF ℕ) : CNF ℕ :=
  if narrow φ then List.replicate φ.numVars [(0,true),(0,false)] ++ φ
  else List.replicate (φ.numVars + φ.length) []

@[fun_prop]
theorem poly_satInput : ComputableInPolyTime satInput encCNF encCNF := by
  unfold encCNF
  polytime [satInput,narrow]

theorem satInput_size (φ : CNF ℕ) : inputSize (satInput φ) = size φ := by
  have hw : Width (satInput φ) := by
    intro c hc
    unfold satInput at hc
    split at hc
    · rename_i h
      rcases List.mem_append.mp hc with hm|hm
      · rw [(List.mem_replicate.mp hm).2]; decide
      · exact (narrow_iff _).mp h _ hm
    · rw [(List.mem_replicate.mp hc).2]; decide
  rw [inputSize_width hw]
  unfold satInput
  split <;> simp [size]

theorem satInput_iff (φ : CNF ℕ) : φ ∈ KSAT 3 ↔ satInput φ ∈ SAT := by
  change Width φ ∧ φ.Satisfiable ↔ (satInput φ).Satisfiable
  unfold satInput
  split
  · rename_i h
    rw [and_iff_right ((narrow_iff _).mp h)]
    constructor
    · rintro ⟨σ,hσ⟩
      refine ⟨σ,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
      intro c hc
      rcases List.mem_append.mp hc with hm|hm
      · rw [(List.mem_replicate.mp hm).2,Clause.eval_eq_true_iff]
        exact ⟨(0,σ 0),by cases hv : σ 0 <;> simp,rfl⟩
      · exact (CNF.eval_eq_true_iff _ _).mp hσ c hm
    · rintro ⟨σ,hσ⟩
      refine ⟨σ,(CNF.eval_eq_true_iff _ _).mpr ?_⟩
      intro c hc
      exact (CNF.eval_eq_true_iff _ _).mp hσ c (List.mem_append.mpr (.inr hc))
  · rename_i h
    refine iff_of_false (fun hw => h ((narrow_iff _).mpr hw.1)) ?_
    have hl : φ.length ≠ 0 := by
      intro hzero
      rw [List.length_eq_zero_iff.mp hzero] at h
      exact h rfl
    rintro ⟨σ,hσ⟩
    exact Bool.false_ne_true ((CNF.eval_eq_true_iff _ _).mp hσ []
      (List.mem_replicate.mpr ⟨by omega,rfl⟩))

end DSA.Hardness.Randomized
