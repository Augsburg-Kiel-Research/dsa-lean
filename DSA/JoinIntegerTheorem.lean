/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPairTheorem
public import DSA.JoinUnitGap

@[expose] public section

/-!
# Single-exponential machine from integer joins

The integer local hypothesis changes only the polynomial choice
of M. The machine and queue transfer are shared with the proof
for equal pairs.
-/
namespace DSA.Join.BatchPair

namespace Tape

def unitChoice (c m k d : ℕ) := unitCells c m k (count d) (accuracy d)

theorem unit_choice_poly (c m k : ℕ) : Polynomial (unitChoice c m k) := by
  have hr := ((Polynomial.num 128).mul count_poly).mul (accuracy_poly.pow 3)
  have ht := (((Polynomial.num 2).mul hr).mul accuracy_poly).mul ((Polynomial.num 8).mul hr)
  have hc := (Polynomial.num c).mul (ht.pow m)
  have hd := ((Polynomial.num 2).mul accuracy_poly).mul (count_poly.mul ht)
  exact ((Polynomial.num 4).mul accuracy_poly).add ((hd.mul hc).pow k)

theorem unit_sufficient {c m k : ℕ} (law : Units.LocalLaw c m k) (hk : 0 < k) :
    Sufficient (unitChoice c m k) := by
  have hp (d : ℕ) (hd : 0 < d) : 0 < unitChoice c m k d := by
    unfold unitChoice unitCells accuracy
    positivity
  refine ⟨hp,?_⟩
  intro d hd n Y R hc hx
  exact unit_reduction R law hk (A := accuracy d) (by simp [params,one_div]) le_rfl hc hx

end Tape

theorem adding_one_unit {c m d : ℕ} (law : Units.LocalLaw c m d) (hd : 0 < d) :
    Tape.Single :=
  Tape.single (Tape.unit_choice_poly c m d) (Tape.unit_sufficient law hd)

end DSA.Join.BatchPair
