/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireCall

public import DSA.Hardness.WireGridFamily
public import DSA.Hardness.WireFillTime

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace GridProgram
open GridPadding ComputableInPolyTime

def enhanced (full : Bool) (n : ℕ) (φ : CNF ℕ) : List Job :=
  let M := n*count φ
  extend full (largePeak M) (slots M) (largeSchedule n φ)

theorem poly_enhanced (full : Bool) (n : ℕ) :
    ComputableInPolyTime (enhanced full n) encCNF (encList encJob) := by
  have t : ComputableInPolyTime slots encUnary encUnary :=
    unary_add' (unary_add' (unary_mul' (unary_mul' (const 56) GridPadding.poly_bits) GridPadding.poly_rows)
      (unary_mul' (const 12) GridPadding.poly_side)) (const 18)
  cases full
  · exact poly_largeSchedule n
  · exact poly_fill (poly_largePeak.comp (poly_repeatedCount n)) (t.comp (poly_repeatedCount n))
      (poly_largeSchedule n)

def Separates (full : Bool) (A : Set Query) : Prop :=
  ∀ x : Query, Family full x → ∀ h : Proper x.2.2,
    ((read x.2.2 h).Feasible x.2.1 → x ∈ A) ∧
    (x ∈ A → (read x.2.2 h).Feasible ((1+1/(x.1 : ℝ))*x.2.1))

variable {s : List Job} {H : Finset ℕ} {K N d : ℕ} {γ : ℝ} {Y : Prop}

theorem PrintedGap.extended {ι : Type} [Fintype ι] {P : Prefix ι}
    (g : PrintedGap s H K γ Y) (dim : Dimensions P K N) (p : Prints (job P) s)
    (hd : 0 < d) (hk : K ≤ 2^d) (cmp : 1/(d : ℝ) < γ/(Real.log K/Real.log 2))
    {full : Bool} {A : Set Query} (sep : Separates full A) :
    Y ↔ (d,K,extend full K N s) ∈ A := by
  obtain ⟨hp,same⟩ := dim.same p full g.proper
  obtain ⟨yes,no⟩ := sep _ (dim.valid p hd hk full) hp
  have pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (by have := g.low; omega)
  constructor
  · intro y
    exact yes ((same _).mpr (g.accept y))
  · intro a
    by_contra n
    exact (not_lt_of_ge (g.reject n _ ((same _).mp (no a))))
      (mul_lt_mul_of_pos_right (add_lt_add_right cmp 1) pos)

private theorem extended_formula {M V : ℕ} (F : Formula M V) (pos : 0 < M)
    (g : PrintedGap s H (largePeak M) γ Y)
    (p : Prints (job (largeOutput F pos)) s)
    (hd : 0 < d) (hk : largePeak M ≤ 2^d)
    (cmp : 1/(d : ℝ) < γ/(Real.log (largePeak M)/Real.log 2))
    {full : Bool} {A : Set Query} (sep : Separates full A) :
    Y ↔ (d,largePeak M,extend full (largePeak M) (slots M) s) ∈ A :=
  g.extended (dimensions F pos) p hd hk cmp sep

private theorem extended_schedule (φ : CNF ℕ) {n : ℕ} (hn : 0 < n)
    (g : PrintedGap (largeSchedule n φ) H (largePeak (n*count φ)) γ Y)
    (hd : 0 < d) (hk : largePeak (n*count φ) ≤ 2^d)
    (cmp : 1/(d : ℝ) < γ/(Real.log (largePeak (n*count φ))/Real.log 2))
    {full : Bool} {A : Set Query} (sep : Separates full A) :
    Y ↔ (d,largePeak (n*count φ),enhanced full n φ) ∈ A :=
  extended_formula ((ClauseInput.source φ).replicate n) (Nat.mul_pos hn (count_bounds φ).1)
    g (largeSchedule_correct n φ hn) hd hk cmp sep

theorem enhanced_call {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b) :
    ∃ C, ∀ full, Transfer.Call (Separates full) C := by
  let n := copies b
  let a := degree n L p
  have pos : 0 < largeGain b := (large_print h []).positive
  obtain ⟨C,hC,hg⟩ := gain a pos
  have cp := Nat.zero_lt_of_lt hC
  refine ⟨C,fun full => ⟨cp,_,
    (reduce_using h.time (poly_accuracy C poly_inputSize) (poly_repeatedCount n)
      poly_largePeak (poly_enhanced full n)),fun _ => rfl,?_⟩⟩
  intro A sep φ
  have gap := large_print h φ
  have hs : 2 ≤ inputSize φ := le_max_left _ _
  have bound := (power_bound h (copies_pos b) φ).2
  obtain ⟨le,lt⟩ := DSA.Hardness.separation hs gap.low bound hC hg
  exact extended_schedule (f φ) (copies_pos b) gap (exponent_bounds hs cp).1 le lt sep

theorem enhanced_conclusions {f : CNF ℕ → CNF ℕ} {L p : ℕ} {b : ℚ} (h : GapMap f L p b) :
    ∃ C, ∀ full, Transfer.Conclusions (Separates full) C := by
  obtain ⟨C,g⟩ := enhanced_call h
  exact ⟨C,fun full => (g full).deterministic⟩

end GridProgram
end DSA.Hardness.Wire
