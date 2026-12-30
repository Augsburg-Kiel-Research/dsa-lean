/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionRoundRows

/-!
# Recovery of addresses for the nominal objects

The first multiplier is the grid unit. The second leaves room for
the internal packings of the boxes. The machine acts on the rational
output list in the same order as the original nominal rows.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def recoverFactor (D : ℕ) := (1 + tau D) * (tiny D / D)

def scaleAddresses (c : ℚ) (ys : List ℚ) := ys.map (fun v => c * v)

def recoverRows (p : ℕ × ℚ × List ℚ) :=
  scaleAddresses (recoverFactor (degree p.1 p.2.1)) p.2.2

abbrev recoverCode := encProd encUnary (encProd encRat outputCode)

variable {α : Type} {E : α ↪ Tape} {d : α → ℕ} {c : α → ℚ} {ys : α → List ℚ}

theorem recoverFactor_time (hd : ComputableInPolyTime d E encUnary) :
    ComputableInPolyTime (fun u => recoverFactor (d u)) E encRat :=
  rat_mul' (rat_add' (const 1) (tau_time hd)) (unit_time hd)

theorem scaleAddresses_time (hc : ComputableInPolyTime c E encRat)
    (hy : ComputableInPolyTime ys E outputCode) :
    ComputableInPolyTime (fun u => scaleAddresses (c u) (ys u)) E outputCode := by
  apply mapWithInput hy
  exact rat_mul' (hc.comp (fst _ _)) (snd _ _)

theorem recoverRows_time : ComputableInPolyTime recoverRows recoverCode outputCode :=
  scaleAddresses_time (recoverFactor_time (degree_time (fst _ _) (snd _ _).fst')) (snd _ _).snd'

theorem recoverRows_eq {n : ℕ} (ε : ℚ) (y : Fin n → ℚ) :
    recoverRows (Rounding.accuracy ε,ε,List.ofFn y) =
      List.ofFn (fun i => recoverFactor (Sweep.D (ε/8)) * y i) := by
  simp only [recoverRows,scaleAddresses,degree_eq,List.map_ofFn]
  rfl

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {ε : ℚ}
    {y : ι → ℝ} {a C H : ℝ}

theorem nominal_approx (hd : 1024 ≤ D) (hl : ∀ i, tiny D ≤ X.height i)
    (hp : X.peak ≤ 1 + 6 * tau D) (hy : ((grid D hd).rounded X).Approx a y C) :
    X.Approx (a * Rounding.loss D)
      (fun i => ((grid D hd).unit : ℝ) * y i) ((grid D hd).unit * C) :=
  (covers hd hl hp).transfer hy

theorem nominal_space (hd : 1024 ≤ D) (hl : ∀ i, tiny D ≤ X.height i)
    (hp : X.peak ≤ 1 + 6 * tau D) (hy : ((grid D hd).rounded X).Fits y C) :
    (X.scale (1 + tau D) (by have := tau_pos hd; positivity)).Fits
      (fun i => (recoverFactor D : ℝ) * y i) (recoverFactor D * C) := by
  have hh := X.scale_fits (show 0 < 1 + tau D by have := tau_pos hd; positivity)
    ((covers hd hl hp).down hy)
  simp only [recoverFactor,Rat.cast_mul,mul_assoc]
  exact hh

/-- If the comparison has supplied the nominal solution in peak units,
the two rounds of dilation and the reserve for the boxes fit the full
accuracy budget. -/
theorem recovery_bound (hε : 0 < ε) (hl : ∀ i, tiny (Sweep.D (ε/8)) ≤ X.height i)
    (hp : X.peak ≤ 1 + 6 * tau (Sweep.D (ε/8))) (ha : 0 ≤ a) (hh : 0 ≤ H)
    (hy : ((grid (Sweep.D (ε/8)) (precision_large hε)).rounded X).Approx a y C)
    (hf : X.Feasible ((1 + (ε:ℝ)/8) * H)) :
    (recoverFactor (Sweep.D (ε/8)) : ℝ) * C ≤ a * (1 + ε) * H := by
  let D := Sweep.D (ε/8)
  have he := (nominal_approx (precision_large hε) hl hp hy).2 _ hf
  have ht : 0 ≤ ((1 + tau D : ℚ) : ℝ) := by
    exact_mod_cast (show 0 ≤ 1 + tau D by have := tau_pos (precision_large hε); unfold D; positivity)
  have hb : ((1 + tau D : ℚ) : ℝ) * (Rounding.loss D : ℝ) * (1 + (ε:ℝ)/8) ≤ 1 + ε := by
    exact_mod_cast ratio_bound hε
  change (((1 + tau D) * (grid D (precision_large hε)).unit : ℚ) : ℝ) * C ≤ _
  rw [Rat.cast_mul,mul_assoc]
  apply (mul_le_mul_of_nonneg_left he ht).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb ha) hh)
  unfold D
  ring

end DSA.Reduction
