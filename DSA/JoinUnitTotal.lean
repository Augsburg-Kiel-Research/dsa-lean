/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUnitStep

@[expose] public section

/-!
# Accumulating one-unit joins

The induction counts remaining units and carries along exact
peak equality. No assumption on the order of the queues is
needed for this version.
-/
namespace DSA.Join.Units
open Finset Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : Instance ι} {u : ι → ℕ} {tag : ι → κ} {init e g : κ → ℕ} {S : ℕ} {q : κ}

def LocalLaw (c m d : ℕ) : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β]
    {A : Instance α} {B : Instance β} {f : α → β} {P : β → Prop} {r : ℕ},
    Operation A B f P r → 1 ≤ A.peak →
    ((opt B-opt A)/A.peak)^d * A.peak ≤ ((c:ℝ)*(r:ℝ)^m)^d

variable {c m d : ℕ}

theorem Plan.total (h : Plan X u tag init S) (he : e ≤ init)
    (law : LocalLaw c m d) (hd : 0 < d) {D : ℝ} (hD : 0 < D)
    (ht : (D*((c:ℝ)*(S:ℝ)^m))^d ≤ (X.peak:ℝ)) (hp : 1 ≤ X.peak) :
    (h.atState he).peak = X.peak ∧
    opt X ≤ opt (h.atState he) + ((∑ r, e r : ℕ):ℝ)*(1/D*X.peak) := by
  induction e using WellFounded.induction (measure (fun g : κ → ℕ => ∑ r, g r)).wf with
  | h e ih =>
  by_cases hn : e = 0
  · subst e
    have hh := h.zero
    simp [hh.1,hh.2]
  obtain ⟨q,hq⟩ := Function.ne_iff.mp hn
  have hh : 0 < e q := Nat.pos_of_ne_zero hq
  let g (r : κ) := if r = q then e r - 1 else e r
  have hs : Step e g q := by
    refine ⟨by simp [g,Nat.sub_add_cancel hh],fun r hr => by simp [g,hr]⟩
  have hl := hs.decrease
  have hu := hs.le.trans he
  obtain ⟨hk,hy⟩ := ih g (show ∑ r, g r < ∑ r, e r by omega) hu
  obtain ⟨r,hr,hg⟩ := h.operation he hs
  have hz := hg.formed.peak.symm.trans hk
  have hi := law hg (hp.trans_eq hz.symm)
  rw [hz] at hi
  have hp' : (0:ℝ) < X.peak := Rat.cast_pos.mpr (zero_lt_one.trans_le hp)
  have hc : ((c:ℝ)*(r:ℝ)^m)^d ≤ ((c:ℝ)*(S:ℝ)^m)^d :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hr) _) (by positivity)) _
  have hx := (div_le_iff₀ hp').mp
    (BatchPair.savings hd hD (by positivity) hp' ht (hi.trans hc))
  refine ⟨hz,?_⟩
  rw [hl,Nat.cast_add,Nat.cast_one]
  linarith

end DSA.Join.Units
