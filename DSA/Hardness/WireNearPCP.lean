/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireNear
public import DSA.Hardness.SourcePCP
import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

@[expose] public section

/-!
# An initial graph suffices for the sharper bounds

The arithmetic PCP already gives the polynomial-size source. To obtain
the stronger clause bound, the additional hypothesis here supplies the
initial constraint graph over the selected 128-symbol alphabet. CSLib
performs gap amplification and the translation to width-three clauses.
The size input is computed from the original SAT formula.
-/

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Cslib.PCP Cslib.PCP.Encoded

/-- A polynomial-time initial graph construction for SAT with perfect
completeness and an inverse-polylogarithmic gap. The edge count and gap
are measured using the bit length of the padded clause count after
width-three splitting. All four constants are independent of the input. -/
def InitialGraph : Prop :=
  ∃ (graph : CNF ℕ → Graph (SelectedAlphabet → SelectedAlphabet → Bool)) (A B a b : ℕ),
    ComputableInPolyTime graph encCNF (Graph.encoding encConstraintTable) ∧
    (∀ φ, (graph φ).WellFormed) ∧
    (∀ φ, (graph φ).edges.length ≤ A * (inputSize φ + 1) * ((inputSize φ).size + 1)^a) ∧
    (∀ φ ∈ SAT, ((graph φ).toGraph id).Satisfiable) ∧
    ∀ φ ∈ SATᶜ, 1 ≤ (B * ((inputSize φ).size + 1)^b : ℕ) * ((graph φ).toGraph id).unsatVal

private theorem bit_length {S : ℕ} (h : 2 ≤ S) : S.size + 1 ≤ 3 * Nat.clog 2 S := by
  have pos := Nat.clog_pos (by decide : 1 < 2) h
  have le : S.size ≤ Nat.clog 2 S + 1 :=
    Nat.size_le.mpr ((Nat.le_pow_clog (by decide : 1 < 2) S).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))
  omega

theorem Near.of_bit_length {f : CNF ℕ → CNF ℕ} {C q : ℕ}
    (size : ∀ φ, (f φ).length ≤ C * (inputSize φ + 1) * ((inputSize φ).size + 1)^q) :
    Near f q := by
  refine ⟨C * 2 * 3^q,fun φ => ?_⟩
  have two : 2 ≤ inputSize φ := le_max_left _ _
  calc
    _ ≤ _ := size φ
    _ ≤ C * (2 * inputSize φ) * (3 * Nat.clog 2 (inputSize φ))^q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C (by omega)) (Nat.pow_le_pow_left (bit_length two) _)
    _ = _ := by rw [Nat.mul_pow]; ac_rfl

theorem Near.polynomial {f : CNF ℕ → CNF ℕ} {q : ℕ} (h : Near f q) :
    ∃ L, ∀ φ : CNF ℕ, (f φ).length ≤ L * (φ.to3CNF.length + 1)^(q+1) := by
  obtain ⟨E,he⟩ := h
  refine ⟨E * 2^(q+1),fun φ => ?_⟩
  have le : inputSize φ ≤ 2 * (φ.to3CNF.length + 1) := by unfold inputSize; omega
  have log : Nat.clog 2 (inputSize φ) ≤ inputSize φ :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  calc
    _ ≤ _ := he φ
    _ ≤ E * inputSize φ * (inputSize φ)^q :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left log _)
    _ = E * (inputSize φ)^(q+1) := by rw [pow_succ]; ac_rfl
    _ ≤ E * (2 * (φ.to3CNF.length + 1))^(q+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]

/-- The gap map and the nearly linear clause bound hold for the same
compiler. Only the initial graph is assumed. -/
theorem InitialGraph.source (hg : InitialGraph) :
    ∃ f L p q, GapMap f L p ClauseInput.beta ∧ Near f q := by
  obtain ⟨graph,A,B,a,b,time,well,edges,yes,no⟩ := hg
  have sz : ComputableInPolyTime inputSize encCNF encNat :=
    ComputableInPolyTime.unary_to_binary.comp poly_inputSize
  obtain ⟨f,C,q,hf,hy,hn,hs⟩ :=
    exists_nearLinear_clause_reduction_GapThreeSAT_of_initial_graph
      (Q := PromiseProblem.ofSet SAT) time well sz edges yes no
  have near := Near.of_bit_length hs
  obtain ⟨L,hl⟩ := near.polynomial
  rw [yes_GapThreeSAT] at hy
  refine ⟨f,L,q+1,q,⟨by norm_num [beta],by norm_num [beta],hf,fun φ h => hy h,?_,hl⟩,near⟩
  intro φ h
  have n := (mem_no_GapThreeSAT (by norm_num : (1:ℝ)-1/(3*2^77) < 1)).mp (hn h)
  refine ⟨n.1,?_⟩
  simpa only [beta,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,
    sub_sub_cancel] using n.2

end DSA.Hardness.Wire
