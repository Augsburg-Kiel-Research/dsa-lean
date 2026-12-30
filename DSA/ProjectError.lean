/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectLoad

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The parity bit costs at most one extra copy of each ordinary
room label. Even with this extra factor the same choice of τ covers
the transfer error and the integral rounding of all boxes. -/

namespace Params
variable (p : Params)

theorem τ_budget : 1000*p.τ*(p.N:ℚ)^2 = p.b^2*p.η := by
  have hn := p.Np
  unfold τ
  field_simp

theorem error_small : p.error ≤ p.b*p.tip := by
  have hn := p.N1
  have hp := p.τp
  have hs : (Fintype.card (Label p):ℚ) = 2*p.N + 1 := by
    simp [Fintype.card_option,Fintype.card_prod]
  have h1 : p.error ≤ 34*p.N*p.τ := by
    rw [error,hs]
    linarith [mul_le_mul_of_nonneg_right hn p.τp.le,
      mul_le_mul_of_nonneg_left p.Bτ
        (show 0 ≤ (1:ℚ)+(2*p.N+1) by positivity)]
  refine h1.trans ?_
  unfold tip
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr p.Np)
  rw [mul_assoc p.b,div_mul_cancel₀ _ (Nat.cast_pos.mpr p.Np).ne']
  have hu := mul_le_of_le_one_right (sq_nonneg p.b) p.η1
  linarith [p.τ_budget,mul_nonneg hp.le (sq_nonneg (p.N:ℚ))]

theorem error_b : p.error ≤ p.b := by
  have hh : p.tip ≤ 1 := (div_le_self p.bp.le p.N1).trans p.b1
  exact p.error_small.trans (mul_le_of_le_one_right p.bp.le hh)

theorem box_small : p.B ≤ p.η*p.tip := by
  apply p.Bτ.trans
  have hh : p.b^2 ≤ p.b := by simpa [sq] using mul_le_of_le_one_left p.bp.le p.b1
  have ht := mul_le_mul_of_nonneg_right hh p.ηp.le
  have hn : (p.N:ℚ) ≤ (p.N:ℚ)^2 := by nlinarith [p.N1]
  unfold tip
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr p.Np)
  rw [mul_assoc p.η,div_mul_cancel₀ _ (Nat.cast_pos.mpr p.Np).ne']
  linarith [p.τ_budget,mul_le_mul_of_nonneg_left hn p.τp.le,
    mul_nonneg p.τp.le (sq_nonneg (p.N:ℚ))]

theorem fit_small {w L : ℚ} (hw : 0 ≤ w) (h : p.b*w ≤ L) :
    p.η*w ≤ Box.rho p.b*L := by
  have hp := Box.rho_pos p.bp
  have hm := mul_le_mul_of_nonneg_left h hp.le
  unfold η
  linarith [mul_nonneg (mul_pos p.bp hp).le hw]

def overhead := (1+p.b)*((p.q:ℚ)+7)*p.b
def nominal := p.stretch (p.q+1) + p.overhead

theorem overhead_pos : 0 < p.overhead :=
  mul_pos (mul_pos (add_pos zero_lt_one p.bp) (by positivity)) p.bp

theorem nominal_ge : 1 ≤ p.nominal :=
  (p.stretch_one _).trans (le_add_of_nonneg_right p.overhead_pos.le)

theorem b_exact : ((p.q:ℚ)+1)*p.b = p.ε/128 := by
  unfold b
  field_simp

theorem stretch_small : p.stretch (p.q+1) ≤ 1+6*(p.ε/128) := by
  have h (n : ℕ) : p.stretch n*(1-3*n*p.b) ≤ 1 := by
    induction n with
    | zero => simp [stretch]
    | succ n ih =>
      have h1 := mul_nonneg (show 0 ≤ p.stretch n by linarith [p.stretch_one n])
        (mul_nonneg (show 0 ≤ (n:ℚ)+1 by positivity) (sq_nonneg p.b))
      rw [show p.stretch (n+1) = p.stretch n*(1+3*p.b) from pow_succ _ _,Nat.cast_add,
        Nat.cast_one]
      linarith
  have hh := h (p.q+1)
  rw [Nat.cast_add,Nat.cast_one,mul_assoc (3:ℚ),p.b_exact] at hh
  apply le_of_mul_le_mul_right _ (show 0 < 1-3*(p.ε/128) by linarith [p.one])
  nlinarith [p.one,p.he]

theorem nominal_le : p.nominal ≤ 1+14*(p.ε/128) := by
  have hq : (p.q:ℚ)+7 ≤ 4*((p.q:ℚ)+1) := by linarith [p.q1]
  have hh : (1+p.b)*((p.q:ℚ)+7) ≤ 2*(4*((p.q:ℚ)+1)) :=
    mul_le_mul (by linarith [p.b1]) hq (by positivity) (by norm_num)
  unfold nominal overhead
  linarith [p.stretch_small,mul_le_mul_of_nonneg_right hh p.bp.le,p.b_exact]

theorem ratio : (1+p.τ)*(1+p.b)*(p.nominal*(1+p.b)) ≤ 1+p.ε := by
  have hb : p.b ≤ p.ε/128 := p.b_exact ▸
    le_mul_of_one_le_left p.bp.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have ht := (p.τη.trans p.ηb).trans hb
  have hp := p.bp
  have he := p.he
  have hτ := p.τp
  have hn := p.nominal_ge
  have h1 : (1+p.τ)*(1+p.b) ≤ 1+3*(p.ε/128) := by
    nlinarith [p.one]
  have h2 : (1+p.τ)*(1+p.b)*(1+p.b) ≤ 1+5*(p.ε/128) := by
    nlinarith [mul_le_mul h1 (show 1+p.b ≤ 1+p.ε/128 by linarith)
      (by positivity) (by positivity),p.one]
  calc
    _ = (1+p.τ)*(1+p.b)*(1+p.b)*p.nominal := by ring
    _ ≤ (1+5*(p.ε/128))*(1+14*(p.ε/128)) :=
      mul_le_mul h2 p.nominal_le (by linarith) (by positivity)
    _ ≤ 1+p.ε := by nlinarith [p.one]

end Params

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}

namespace Frame
variable (Q : Frame X p y H)

def spill := ((p.q:ℚ)+7)*p.b*Q.U

omit [Fintype ι] [DecidableEq ι] in
theorem spill_bound : 3*p.b + Q.cost + p.error ≤ Q.spill := by
  unfold spill cost
  linarith [mul_le_mul_of_nonneg_left Q.one p.bp.le,p.error_b]

omit [Fintype ι] [DecidableEq ι] in
theorem spill_ge : p.b ≤ Q.spill :=
  le_trans (le_mul_of_one_le_left p.bp.le (by linarith [p.q1] : 1 ≤ (p.q:ℚ)+7))
    (le_mul_of_one_le_right (mul_nonneg (by positivity) p.bp.le) Q.one)

omit [Fintype ι] [DecidableEq ι] in
theorem zone_end : Q.zone.2 + (1+p.b)*Q.spill = p.nominal*Q.U := by
  unfold zone spill f Params.nominal Params.overhead
  dsimp only
  ring

end Frame

end
end DSA.Project
