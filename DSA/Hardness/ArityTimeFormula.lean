/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeOutput
public import DSA.Hardness.ArityCountPadding

@[expose] public section

/-!
# Canonical fixed-round outputs

For a formula and a number of rounds, the arity, the padding and
all time windows are determined before an assignment is considered.
-/

namespace DSA.Hardness.Triples.ArityPadding

variable {M V p r L : ℕ} (t : ℕ) (F : Formula M V)

def fromScale (s : Arity.Scale (21*M+p) r t L) :=
  s.output (values p F) (witnesses p F)

def output := fromScale t F (scale t M)

theorem fromScale_peak (s : Arity.Scale (21*M+p) r t L) :
    (fromScale t F s).input.peak = ((4*(2*r^2)*(420*L*r^t) : ℕ) : ℚ) :=
  s.output_peak (canonical_lists p F)

theorem output_peak : (output t F).input.peak = (peak t M : ℚ) :=
  fromScale_peak t F (scale t M)

theorem fromScale_distinct (s : Arity.Scale (21*M+p) r t L) :
    (fromScale t F s).heights.card ≤ 11*t+6 :=
  s.distinct (values p F) (witnesses p F)

theorem distinct : (output t F).heights.card ≤ 11*t+6 :=
  fromScale_distinct t F (scale t M)

abbrev Job := (scale t M).Job (values (extra t M) F) (witnesses (extra t M) F)

theorem jobs : Fintype.card (Job t F) ≤ (56*bits t M+35)*rows t M :=
  (scale t M).jobs (values (extra t M) F) (witnesses (extra t M) F)

theorem fromScale_slots (s : Arity.Scale (21*M+p) r t L) :
    (fromScale t F s).T+1 = 56*L*(21*M+p)+(5*r-3)*t+4*r+18 :=
  s.slots (values p F) (witnesses p F)

theorem slots : (output t F).T+1 =
    56*bits t M*rows t M+(5*side t M-3)*t+4*side t M+18 :=
  fromScale_slots t F (scale t M)

variable {F}

theorem fromScale_yes (s : Arity.Scale (21*M+p) r t L)
    {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (fromScale t F s).Packed y (4*(2*r^2)*(420*L*r^t)) := by
  obtain ⟨B,hB,hq⟩ := padded_perfect p F ha
  obtain ⟨plan⟩ := plan_of_matching _ (by omega) (canonical_lists p F) B hB hq
  exact s.yes plan

theorem yes {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ y, (output t F).Packed y (peak t M) :=
  fromScale_yes t (scale t M) ha

end DSA.Hardness.Triples.ArityPadding
