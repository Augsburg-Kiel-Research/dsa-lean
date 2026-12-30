/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireRoundsPrint
public import DSA.Hardness.WireRoundsRead
public import DSA.Hardness.WireRoundsMargin

@[expose] public section

namespace DSA.Hardness.Wire.Round
open Triples

private theorem from_jobs {I : Type} [Fintype I] {P : Prefix I} {s : List Job}
    {d m : ℕ} {Y : Prop} {A : Set Query} {two : Bool} {δ : ℝ}
    (h : Prints (job P) s) (hd : 0 < d) (low : 2 ≤ m) (bound : m ≤ 2^d)
    (pk : P.input.peak = ((m * capacity two : ℕ) : ℚ))
    (demands : ∀ i, P.height i ∈ allowed two) (sep : Separates two A)
    (yes : Y → P.RoundSAP m (capacity two))
    (no : ¬Y → ∀ N, P.RoundUFP N (capacity two) → (1+δ)*m ≤ (N : ℝ))
    (lt : 1/(d : ℝ) < δ) :
    Valid two (d,m,s) ∧ (Y ↔ (d,m,s) ∈ A) := by
  have hx := valid h hd low bound pk demands
  have strict := mul_lt_mul_of_pos_right (add_lt_add_right lt 1)
    (Nat.cast_pos.mpr (by omega : 0 < m) : (0 : ℝ) < m)
  exact ⟨hx,separates h hx sep yes no strict⟩

theorem formula_gap (two : Bool) {M V b d : ℕ} {F : Formula M V} {β : ℝ}
    {Y : Prop} {A : Set Query} {s : FormulaTable}
    (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (sep : Separates two A) (p : Represents s F)
    (hd : 0 < d) (bound : 21*M ≤ 2^d)
    (lt : 1/(d : ℝ) < fraction β 21 b / (factor two * Rounds.bits M)) :
    let x := (d,21*M,(if two then program14 else program24) M s)
    Valid two x ∧ (Y ↔ x ∈ A) := by
  have low : 2 ≤ 21*M := by omega
  cases two
  · have pk : (Rounds.output F hM).input.peak = (((21*M)*24 : ℕ) : ℚ) :=
      Tests.program_peak (canonical_lists 0 F) (Rounds.bits M) (by omega) (by decide : 6 ≤ 6)
    exact from_jobs (two := false) (Y := Y) (printed24 p hM) hd low bound pk
      (Rounds.demands F hM) sep
      (fun y => (hy y).elim fun _ ha => Rounds.yes hM ha)
      (fun k _ hf => Rounds.gap hM hb hβ (hn k) hf) lt
  · exact from_jobs (two := true) (Y := Y) (printed14 p hM) hd low bound
      (TwoRounds.peak F hM) (TwoRounds.demands F hM) sep
      (fun y => (hy y).elim fun _ ha => TwoRounds.yes hM ha)
      (fun k _ hf => TwoRounds.gap hM hb hβ (hn k) hf) lt

end DSA.Hardness.Wire.Round
