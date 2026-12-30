/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinComparison
public import DSA.Coloring

@[expose] public section

/-!
# An absolute bound on the optimum divided by the peak

At peak one, requests up to the threshold ρ(1) use the local packing.
The taller requests use interval coloring, at one unit of height per
color. The resulting constant suffices even for very small K/s.
-/

namespace DSA.Join
open Finset Box Box.Algorithm
open scoped Classical

variable {ι : Type} [Fintype ι]

def rows : ℕ := ⌈1 / rho 1⌉₊
def factor : ℕ := rows + 2

theorem unit_ceiling (X : Instance ι) (h : X.peak ≤ 1) : opt X ≤ factor := by
  let e := Fintype.equivFin ι
  let : LinearOrder ι := LinearOrder.lift' e e.injective
  let S := univ.filter fun i => X.height i ≤ rho 1
  let G := univ.filter fun i => ¬ X.height i ≤ rho 1
  have sm (i : ι) : i ∈ S ↔ X.height i ≤ rho 1 := by simp [S]
  have lg (i : ι) : i ∈ G ↔ i ∉ S := by simp [G,S]
  have upper (t : ℚ) : ∑ i ∈ X.live t, (if i ∈ S then X.height i else 0) ≤ (1 : ℚ) := by
    refine le_trans (b := X.load t) (sum_le_sum ?_) ((X.load_le_peak t).trans h)
    intro i _
    split
    · exact le_rfl
    · exact (X.pos _).le
  have hm := smallPack_spec X (a := 1) zero_lt_one le_rfl S 1 zero_le_one upper
    (fun i hi => by rw [mul_one]; exact (sm i).mp hi)
  have hc (t : ℚ) : (G.filter fun i => X.Active i t).card ≤ rows := by
    let A := G.filter fun i => X.Active i t
    have hc' : (A.card:ℚ) * rho 1 ≤ 1 := by
      have ha : A ⊆ X.live t := fun i hi => X.mem_live.mpr (mem_filter.mp hi).2
      calc
        _ = ∑ _i ∈ A, rho 1 := by simp
        _ ≤ ∑ i ∈ A, X.height i :=
          sum_le_sum fun i hi => (not_le.mp (mem_filter.mp (mem_filter.mp hi).1).2).le
        _ ≤ X.load t := sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => (X.pos i).le)
        _ ≤ 1 := (X.load_le_peak t).trans h
    have hc'' := ((le_div_iff₀ (rho_pos zero_lt_one)).mpr hc').trans (Nat.le_ceil _)
    exact_mod_cast hc''
  obtain ⟨c,hc,hn⟩ := X.coloring G rows hc
  let y (i : ι) := if i ∈ S then smallPack X 1 S 1 i else 2 + (c i : ℚ)
  have hsmall (i : ι) (hi : i ∈ S) : 0 ≤ y i ∧ y i + X.height i ≤ 2 := by
    simpa [y,hi,show (1:ℚ)+1 = 2 by norm_num] using hm.1 i hi
  have hlarge (i : ι) (hi : i ∉ S) : 2 ≤ y i ∧ y i + X.height i ≤ factor := by
    have hc' : (c i : ℚ) + 1 ≤ rows := by exact_mod_cast hc i ((lg i).mpr hi)
    have h₁ := (X.height_le_peak i).trans h
    simp only [y,ite_eq_right hi,factor,Nat.cast_add,Nat.cast_ofNat]
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  have hv : (2 : ℚ) ≤ factor := by unfold factor; push_cast; simp
  have hs (i j : ι) (hi : i ∉ S) (hj : j ∉ S) (hlt : c i < c j) :
      y i + X.height i ≤ y j := by
    have hc' : (c i : ℚ) + 1 ≤ c j := by exact_mod_cast hlt
    simp only [y,ite_eq_right hi,ite_eq_right hj]
    linarith [(X.height_le_peak i).trans h]
  refine opt_le ⟨fun i => (y i : ℝ),by positivity,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · exact_mod_cast (hsmall i hi).1
    · exact_mod_cast (show (0:ℚ) ≤ 2 by norm_num).trans (hlarge i hi).1
  · intro i
    by_cases hi : i ∈ S
    · exact_mod_cast ((hsmall i hi).2.trans hv)
    · exact_mod_cast (hlarge i hi).2
  · intro i j hne hmeet
    suffices y i + X.height i ≤ y j ∨ y j + X.height j ≤ y i by exact_mod_cast this
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simpa only [y,ite_eq_left hi,ite_eq_left hj] using hm.2 i hi j hj hne hmeet
    · exact Or.inl ((hsmall i hi).2.trans (hlarge j hj).1)
    · exact Or.inr ((hsmall j hj).2.trans (hlarge i hi).1)
    · exact (lt_or_gt_of_ne (hn i ((lg i).mpr hi) j ((lg j).mpr hj) hne hmeet)).imp
        (hs i j hi hj) (hs j i hj hi)

theorem ceiling {X : Instance ι} (hp : 0 < X.peak) :
    opt X ≤ factor * (X.peak : ℝ) := by
  have he := unit_ceiling (X.scale _ (inv_pos.mpr hp))
    (by rw [X.scale_peak, inv_mul_cancel₀ hp.ne'])
  rw [scaled_opt X,Rat.cast_inv,inv_mul_le_iff₀ (Rat.cast_pos.mpr hp),mul_comm] at he
  exact he

end DSA.Join
