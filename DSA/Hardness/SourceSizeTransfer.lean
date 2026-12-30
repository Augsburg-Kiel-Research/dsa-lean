/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SourceSize
public import DSA.Hardness.SourceSizeDecision

@[expose] public section

/-!
# Choosing the accuracy from the original formula size

The constants are independent of the particular output of the
gap reduction. The decision theorem uses no ordering, occurrence
or nonemptiness hypothesis on this width-three CNF.
-/

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL

variable {φ : CNF ℕ} {S A L p C : ℕ} {Y : Prop} {β : ℝ}

theorem peak_low (φ : CNF ℕ) : 2 ≤ peak φ := by
  have s := Basic.scale (count_bounds φ).1
  exact (peak_bounds s.size s.bits s.peak).2.1

theorem decision (hS : 2 ≤ S) (size : peak φ ≤ S^A) (hb : 0 < β) (le : β ≤ 1/2)
    (hy : Y → Width φ ∧ φ.Satisfiable) (hn : ¬Y → Width φ ∧ β ≤ φ.unsatVal)
    (hc : A < C) (large : (A : ℝ) < C*coefficient β) :
    let d := C*Nat.clog 2 S
    S ≤ 2^(d/C) ∧ 2^(d/C) < 2*S ∧ OneCall (output φ) (peak φ) d Y :=
  one_call (promised hb le hy hn) hS (peak_low φ) size hc large

/-- Rational form of the coefficient after normalizing empty clauses,
copying occurrences, padding the triples and applying the storage gap. -/
def rate (b : ℚ) : ℚ :=
  (min b (1/2) / (1+3*(Expansion.degree : ℚ))) /
    (63 * (max 1 (incidence/2) : ℕ) : ℚ) / 15120

theorem rate_cast (b : ℚ) : (rate b : ℝ) = coefficient (min (b : ℝ) (1/2)) := by
  unfold rate coefficient fraction adjusted
  push_cast
  rfl

theorem rate_pos {b : ℚ} (hb : 0 < b) : 0 < rate b := by
  have h := coefficient_pos (lt_min (Rat.cast_pos.mpr hb : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < 1/2))
  rw [← rate_cast,Rat.cast_pos] at h
  exact h

/-- A computable multiplier. Adding the exponent and one makes both
inequalities strict, including when the quotient is integral. -/
def multiplier (L p : ℕ) (b : ℚ) :=
  exponent L p + ⌊(exponent L p : ℚ) / rate b⌋₊ + 1

theorem multiplier_spec (L p : ℕ) {b : ℚ} (hb : 0 < b) :
    exponent L p < multiplier L p b ∧
    (exponent L p : ℝ) < multiplier L p b * coefficient (min (b : ℝ) (1/2)) := by
  have h : (exponent L p : ℚ) < multiplier L p b * rate b := by
    refine (div_lt_iff₀ (rate_pos hb)).mp ((Nat.lt_floor_add_one _).trans_le ?_)
    rw [multiplier,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) _
  rw [← rate_cast]
  exact ⟨by unfold multiplier; omega, by exact_mod_cast h⟩

/-- The gap and size assumptions on an arbitrary PCP output suffice
to obtain a single integer comparison for either output format.
Here `S` counts variables and clauses before applying the PCP. -/
theorem transfer (hS : 2 ≤ S) (size : φ.length ≤ L*(S+1)^p) {b : ℚ} (hb : 0 < b)
    (hy : Y → Width φ ∧ φ.Satisfiable) (hn : ¬Y → Width φ ∧ (b : ℝ) ≤ φ.unsatVal) :
    let C := multiplier L p b
    let d := C*Nat.clog 2 S
    Bounded φ (S^exponent L p) ∧ 0 < C ∧ S ≤ 2^(d/C) ∧ 2^(d/C) < 2*S ∧
      OneCall (output φ) (peak φ) d Y := by
  intro C d
  have bound := polynomial hS size
  have pos := lt_min (Rat.cast_pos.mpr hb : (0 : ℝ) < b) (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨hc,large⟩ := multiplier_spec L p hb
  exact ⟨bound,Nat.zero_lt_of_lt hc,decision hS bound.2 pos (min_le_right _ _) hy
    (fun h => ⟨(hn h).1,(min_le_left _ _).trans (hn h).2⟩) hc large⟩

end DSA.Hardness.Triples.ClauseInput

namespace DSA.Hardness.Triples.SizeBound

variable {ι : Type} [Fintype ι] {P : Prefix ι} {K S C A d : ℕ} (size : SizeBound P K)
include size

/-- Fixed width encoding with three numbers per request and a header
for the number of requests, peak and accuracy denominator. -/
theorem binary (hK : K ≤ 2^d) :
    Fintype.card ι < 2^(d+1) ∧ K < 2^(d+1) ∧ d < 2^(d+1) ∧
      ∀ i, P.start i < 2^(d+1) ∧ P.stop i < 2^(d+1) ∧ P.height i < 2^(d+1) := by
  have large : 2^d < 2^(d+1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  have bound := hK.trans_lt large
  refine ⟨size.jobs.trans_lt bound,bound,Nat.lt_two_pow_self.trans large,?_⟩
  intro i
  obtain ⟨hl,hu,_,hh⟩ := size.fields i
  exact ⟨hl.trans (hu.trans_lt bound),hu.trans_lt bound,hh.trans_lt bound⟩

theorem bit_count (hK : K ≤ S^A) (C : ℕ) :
    (3*Fintype.card ι+3)*(C*Nat.clog 2 S+1) ≤ (3*S^A+3)*(C*S+1) := by
  have low := size.jobs.trans hK
  have hi : Nat.clog 2 S ≤ S := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left C hi) 1)

/-- The multipliers in the integer comparison have at most `2*d+1`
bits. This bound does not depend on the encoding of the returned value. -/
theorem comparison (hK : K ≤ 2^d) (i : ι) :
    0 ≤ ((d : ℤ)+1)*K-d*P.height i ∧
    ((d : ℤ)+1)*K-d*P.height i ≤ (2 : ℤ)^(2*d) ∧
    ((d : ℤ)+1)*K ≤ (2 : ℤ)^(2*d) := by
  have a : (d+1)*K ≤ 2^(2*d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self hK
  have b : d*P.height i ≤ (d+1)*K := Nat.mul_le_mul (Nat.le_succ _) (size.fields i).2.2.2
  have ha : ((d : ℤ)+1)*K ≤ (2 : ℤ)^(2*d) := by exact_mod_cast a
  exact ⟨sub_nonneg.mpr (by exact_mod_cast b),
    (sub_le_self _ (by positivity)).trans ha,ha⟩

end DSA.Hardness.Triples.SizeBound

namespace DSA.Hardness.Triples.ClauseInput
open Cslib.Logic.PL

theorem dimensions (φ : CNF ℕ) : SizeBound (output φ) (peak φ) := by
  unfold output peak
  exact Basic.dimensions (source φ) (count_bounds φ).1

end DSA.Hardness.Triples.ClauseInput
