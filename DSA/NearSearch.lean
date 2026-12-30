/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.NearBudget

@[expose] public section

/-!
# Reduction, exact search and expansion at small precision

This version of the algorithm uses the integer reduction once, at
accuracy 1/(4d), and records natural addresses in a shared dyadic unit.
The proof bounds every output address and the number of extensions of
the exact sweep. These are separate from implementation costs.
-/
namespace DSA.Near
open Machine Reduction

variable {n : ℕ} (X : Instance (Fin n)) (d : ℕ)

def problem := request (compact X d) (quarter d)
def reduced := reduceToIntegers (problem X d)
def answer := recoverFromIntegers (problem X d,solveRows (reduced X d))
def bottoms := (answer X d).map (fun q => ⌊q⌋₊)

def searchConstant : ℕ := 2*(12*18350088194+1)+2

variable {X d} {ε : ℚ}

theorem search [Nonempty (Fin n)] (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d) :
    countRows (reduced X d) ≤ 2 ^ factor searchConstant d * n ∧
    ∃ (y : Fin n → ℚ) (C : ℝ), answer X d = List.ofFn y ∧
      (compact X d).Approx (1+(ε:ℝ)/4) (fun i => (y i : ℝ)) C := by
  obtain ⟨hq,hq'⟩ := quarter_le he hd
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  obtain ⟨m,Z,_,hm,hz,⟨w,hi,_⟩,_,hk,_,ht⟩ :=
    integer_spec (compact X d) hq (by linarith)
  change reduced X d = rows Z at hz
  obtain ⟨⟨y,C,hy,hopt⟩,hc⟩ := solve_spec Z hi
  rw [accuracy_quarter] at hk
  obtain ⟨z,B,heq,hb⟩ := ht 1 zero_le_one y C hopt
  rw [one_mul] at hb
  refine ⟨by rw [hz]; exact hc.trans (extensions hd' (factor_le hd' hk) hm),z,B,?_,hb.1,?_⟩
  · rw [answer,hz,hy]
    exact heq
  · intro H hf
    have hh := hf.choose_spec.nonneg
    exact (hb.2 H hf).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (by exact_mod_cast hq') _) hh)

theorem compact_mass (X : Instance (Fin n)) (hd : 0 < d) :
    (compact X d).mass Finset.univ ≤ (n:ℝ)*(32*n*d) := by
  unfold Instance.mass
  apply (Finset.sum_le_sum (g := fun _ => (32:ℝ)*n*d) (fun i _ => ?_)).trans
  · simp
  · rw [compact_integral]
    exact_mod_cast size_le X d hd i

theorem dyadic_solution [Nonempty (Fin n)] (he : 0 < ε) (h1 : ε ≤ 1) (hd : 1/ε ≤ d) :
    ∃ (b : Fin n → ℕ) (H : ℝ),
      bottoms X d = List.ofFn b ∧
      (∀ i, b i ≤ 64*n^2*d) ∧
      X.Approx (1+ε) (fun i => (step X d:ℝ)*b i) H := by
  obtain ⟨_,y,C,hy,hc⟩ := search (X := X) he h1 hd
  let b := fun i => ⌊y i⌋₊
  have hb : (compact X d).Fits (fun i => (b i:ℝ)) C := by
    have eq (i : Fin n) : ⌊(y i:ℝ)⌋₊ = b i := by
      have hq : (0:ℝ) ≤ y i := hc.1.bottom i
      apply (Nat.floor_eq_iff hq).mpr
      exact ⟨by exact_mod_cast (Nat.floor_le (Rat.cast_nonneg.mp hq)),
        by exact_mod_cast (Nat.lt_floor_add_one (y i))⟩
    simpa only [eq] using (compact_integral X d).floor_fits hc.1
  refine ⟨b,_,by rw [bottoms,hy,List.map_ofFn]; rfl,?_,restore_approx he h1 hd ⟨hb,hc.2⟩⟩
  intro i
  have hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
  have he' : (0:ℝ) < ε := by exact_mod_cast he
  have h1' : (ε:ℝ) ≤ 1 := by exact_mod_cast h1
  have hz : (b i:ℝ) ≤ C := (le_add_of_nonneg_right ((compact X d).height_pos i).le).trans (hb.top i)
  have heq : (b i:ℝ) ≤ 64*(n:ℝ)^2*d := by
    apply (hz.trans (hc.2 _ (compact X d).stacking)).trans
    apply (mul_le_mul (show 1+(ε:ℝ)/4 ≤ 2 by linarith) (compact_mass X hd')
      ((compact X d).mass_nonneg _) (by norm_num)).trans
    exact le_of_eq (by ring)
  exact_mod_cast heq

end DSA.Near
