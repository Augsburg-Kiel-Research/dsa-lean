/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchRedirect
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Integral destinations for one queue

A single fixed assignment satisfies the simultaneous bounds for every
time and rectangle. The allowance at overflow counts only rectangles
whose time window contains the slot under consideration.
-/
namespace DSA.Batch
open Finset
open scoped Classical

variable {ι β ρ : Type} [Fintype ρ] [DecidableEq ρ] [LinearOrder β] [Fintype β]

noncomputable def allowance (J : ρ → Window) (t : ℚ) : Option ρ → ℝ
  | none => 5 + 2*(present J t).card
  | some _ => 5

def assigned (Y : Instance β) (f : β → Option ρ) (r : Option ρ) (t : ℚ) :=
  (Y.live t).filter fun b => f b = r

def atTime (X : Instance ι) (S : Finset ι) (w : ι → Option ρ → ℝ) (r : Option ρ) (t : ℚ) :=
  ∑ i ∈ active X S t, w i r

variable {X : Instance ι} {Y : Instance β} {m : β → Finset ι} {J : ρ → Window}
    {S : Finset ι} {v : ℝ} {w : ι → Option ρ → ℝ}

theorem Line.route (h : Line X Y m S v) (hw : Portions X S J w) :
    ∃ f : β → Option ρ, (∀ b r, f b = some r → Contains (J r) Y b) ∧
      ∀ r t, ((assigned Y f r t).card:ℝ) * v ≤
        atTime X S w r t + allowance J t r * v := by
  let a := send Y m J w v
  have hp := h.positive
  have hs (b : β) : ∑ r, a b r / v = 1 := by
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    rw [show ∑ r, a b r = v from send_sum _,div_self hp.ne']
  obtain ⟨f,hf,hr⟩ := active_round Y h.ordered (fun b r => a b r / v)
    (fun b r => div_nonneg (h.send_nonneg hw b r) hp.le) hs
  refine ⟨f,?_,?_⟩
  · intro b r he
    have hc := hf b
    rw [he] at hc
    by_contra hn
    simp [a,send,kept,hn] at hc
  intro r t
  have hc := (abs_lt.mp (hr r t)).2.le
  simp only [indicator,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_eq_mul_inv,← sum_mul] at hc
  simp only [← div_eq_mul_inv] at hc
  have hx : ((assigned Y f r t).card:ℝ) * v ≤ (∑ b ∈ Y.live t, a b r) + 2*v := by
    rw [← le_div_iff₀ hp,add_div,mul_div_cancel_right₀ _ hp.ne']
    exact (sub_le_iff_le_add'.mp hc)
  apply hx.trans
  cases r with
  | none =>
    rw [allowance,atTime]
    unfold a
    linarith [h.overflow hw t]
  | some r =>
    rw [allowance,atTime]
    unfold a
    linarith [h.rectangle hw r t]

end DSA.Batch
