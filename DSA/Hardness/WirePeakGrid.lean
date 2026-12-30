/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePeakPromise
import all DSA.Hardness.WireGridQueryPalette

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace PeakProblem
open GridProgram GridPadding

def smallHeights (K : ℕ) (H : Finset ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ d ≤ Nat.clog 2 K ∧ Nat.clog 2 K ≤ 9*d ∧
    H = smallSet d ∧ H.card = 5*d+5 ∧
    ∃ h : ℕ, IsGreatest (H : Set ℕ) h ∧ K = 2*d^2*h ∧
      2*h*(Nat.clog 2 K)^2 ≤ 81*K

noncomputable def logCut (c : ℝ) (K : ℕ) : ℝ := (1+c/(Real.log K/Real.log 2))*K

private theorem grid_logs {d K : ℕ} (h : 2 ≤ d) (hk : K = 4*(2*d^2)*(42*3^d)) :
    d ≤ Nat.clog 2 K ∧ Nat.clog 2 K ≤ 9*d := by
  have eq : K = 336*d^2*3^d := hk.trans (by ring)
  constructor
  · have le : 2^d ≤ K := by
      rw [eq]
      exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d).trans
        (Nat.le_mul_of_pos_left _ (by have : 0 < d := (by omega); positivity))
    by_contra! hlt
    exact (Nat.not_lt_of_le ((Nat.le_pow_clog (by decide : 1 < 2) K)))
      ((Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).trans_le le)
  · apply Nat.clog_le_of_le_pow
    have a : 336 ≤ 2^(5*d) := (by decide : 336 ≤ 2^9).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      _ = _ := eq
      _ ≤ 2^(5*d)*(2^d)^2*(2^2)^d := Nat.mul_le_mul
        (Nat.mul_le_mul a (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
        (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]; congr 1; omega

private theorem grid_domain {M V : ℕ} (F : Formula M V) (pos : 0 < M) :
    smallHeights (smallPeak M) (smallSet (side M)) := by
  let s := GridPadding.scale pos
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  let w := 4*(42*3^side M)
  have eq : smallPeak M = 2*side M^2*w := by unfold smallPeak w; ring
  obtain ⟨le,hi⟩ := grid_logs s.low (K := smallPeak M) rfl
  refine ⟨side M,s.low,le,hi,rfl,?_,w,?_,eq,?_⟩
  · rw [← small_heights F pos]
    exact s.small_distinct v W
  · rw [← small_heights F pos]
    exact GridProgram.highest (s.small_max v W)
  · exact (Nat.mul_le_mul_left (2*w) (Nat.pow_le_pow_left hi 2)).trans_eq (by rw [eq]; ring)

theorem small_peak {f : CNF ℕ → CNF ℕ} {L p q : ℕ} {b : ℚ}
    (h : GapMap f L p b) (near : Near f q) :
    ∃ c : ℝ, 0 < c ∧ Reduction smallHeights (logCut c) q := by
  let n := copies b
  have hp := ClauseInput.positive (Rat.cast_pos.mpr h.positive)
  have hc := fraction_pos hp (by decide : 0 < 126) incidence
  refine ⟨smallGain b,by unfold smallGain; positivity,
    from_count near ((poly_smallQuery n 1).comp h.time) (a := 42336*n) ?_⟩
  intro φ
  have pos := Nat.mul_pos (copies_pos b) (count_bounds (f φ)).1
  have g := small_print h φ
  have hd := grid_domain ((ClauseInput.source (f φ)).replicate n) pos
  refine ⟨⟨g.proper,g.low,g.peak,?_,g.accept,g.reject⟩,?_⟩
  · exact g.palette_eq.symm ▸ hd
  · exact (small_peak_bounds pos).2.trans_eq (Nat.mul_assoc _ n _).symm

end PeakProblem
end DSA.Hardness.Wire
