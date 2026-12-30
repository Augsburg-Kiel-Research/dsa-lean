/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUnitTotal

@[expose] public section

/-!
# Averaging the loss of joining one unit

A unit join absorbs a unit into every designated block of a single
queue. The two instances have the same peak, and both are integral.
The strict inequality in the induction retains the exact average
even when only one queue is used.
-/

namespace DSA.Hardness.Joining
open Join Join.Units Finset
open scoped Classical

/-- Two integral instances related by one queue operation, with a
specified common integer peak and a lower bound on the increase. -/
def UnitGain (r K : ℕ) (gain : ℝ) : Prop :=
  ∃ (ι τ : Type) (_ : Fintype ι) (_ : Fintype τ)
    (A : Instance ι) (B : Instance τ) (f : ι → τ) (P : τ → Prop),
      Operation A B f P r ∧ (∃ w, B.Integral w) ∧ A.peak = K ∧ B.peak = K ∧
        opt A + gain ≤ opt B

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : Instance ι} {u : ι → ℕ} {tag : ι → κ} {init e : κ → ℕ} {S K : ℕ}

private theorem accumulate (p : Plan X u tag init S) (he : e ≤ init)
    (hk : X.peak = (K : ℚ)) {gain : ℝ}
    (small : ∀ r, 2 ≤ r → r ≤ S → ¬ UnitGain r K gain) :
    (p.atState he).peak = K ∧
    opt X ≤ opt (p.atState he) + ((∑ r, e r : ℕ) : ℝ)*gain ∧
    (e ≠ 0 → opt X < opt (p.atState he) + ((∑ r, e r : ℕ) : ℝ)*gain) := by
  induction e using WellFounded.induction (measure (fun g : κ → ℕ => ∑ r, g r)).wf with
  | h e ih =>
  by_cases hn : e = 0
  · subst e
    have hh := p.zero
    simp [hh.1,hh.2,hk]
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hn
  have hh : 0 < e q := Nat.pos_of_ne_zero hq
  let g (r : κ) := if r = q then e r - 1 else e r
  have hs : Copies.Step e g q := by
    refine ⟨by simp [g,Nat.sub_add_cancel hh],fun r hr => by simp [g,hr]⟩
  have hl := hs.decrease
  have hu := hs.le.trans he
  obtain ⟨hp,hy,_⟩ := ih g (show ∑ r, g r < ∑ r, e r by omega) hu
  obtain ⟨r,hr,hg⟩ := p.operation he hs
  have hz := hg.formed.peak.symm.trans hp
  have step : opt (p.atState hu) < opt (p.atState he) + gain := by
    by_contra! h
    exact small r hg.length hr ⟨_,_,inferInstance,inferInstance,_,_,_,_,hg,
      ⟨Units.size u tag g,fun _ => rfl⟩,hz,hp,h⟩
  have lt : opt X < opt (p.atState he) + ((∑ r, e r : ℕ) : ℝ)*gain := by
    rw [hl,Nat.cast_add,Nat.cast_one]
    linarith
  exact ⟨hz,lt.le,fun _ => lt⟩

theorem unit_gain (p : Plan X u tag init S) (hk : X.peak = (K : ℚ))
    {gain : ℝ} (positive : opt (p.atState (show init ≤ init from le_rfl)) < opt X)
    (gap : opt (p.atState (show init ≤ init from le_rfl)) +
      ((∑ r, init r : ℕ) : ℝ)*gain ≤ opt X) :
    ∃ r, 2 ≤ r ∧ r ≤ S ∧ UnitGain r K gain := by
  by_contra! small
  have ne : init ≠ 0 := by
    intro he
    subst init
    exact positive.ne p.zero.1
  exact (accumulate p (show init ≤ init from le_rfl) hk small).2.2 ne |>.not_ge gap

theorem unit_average (p : Plan X u tag init S) (hk : X.peak = (K : ℚ))
    {L count : ℕ} (hK : 0 < K) (hL : 0 < L) (hc : 0 < count)
    (number : ∑ r, init r ≤ count)
    (fit : opt (p.atState (show init ≤ init from le_rfl)) ≤ K)
    (loss : (1+1/(14280*(L : ℝ)))*K ≤ opt X) :
    ∃ r, 2 ≤ r ∧ r ≤ S ∧ UnitGain r K ((K : ℝ)/(count*14280*L)) := by
  have eq : (1+1/(14280*(L : ℝ)))*K = K + (K : ℝ)/(14280*L) := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  rw [eq] at loss
  have improvement : (0 : ℝ) < (K : ℝ)/(14280*L) := by positivity
  apply unit_gain p hk (fit.trans_lt ((lt_add_of_pos_right _ improvement).trans_le loss))
  refine (add_le_add fit (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr number)
    (by positivity : 0 ≤ (K : ℝ)/(count*14280*L)))).trans ?_
  rw [← mul_div_assoc, mul_assoc (count : ℝ), mul_div_mul_left _ _ (by positivity)]
  exact loss

end DSA.Hardness.Joining
