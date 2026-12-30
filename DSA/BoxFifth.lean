/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxSharpPointwise
public import DSA.BoxChoiceTape

@[expose] public section

/-!
# Balancing the two errors in the elementary boxing bound

For k = ⌊log₂(L/h)⌋ choose a dyadic order p such that p⁵(k+1)
lies between L/h and 64 L/h. This uses only integer operations.
We express the final height estimate as a fifth power so it can be
checked over the rationals, with no approximations to real roots.
-/

namespace DSA.Box.Sharp
open Algorithm

theorem order_ge_two (k : ℕ) : 2 ≤ chooseOrder k := by
  simpa only [pow_one,chooseOrder] using Nat.pow_le_pow_right (n := 2) (by decide)
    (show 1 ≤ 1 + (k-(k+1).log2)/5 by omega)

theorem order_bounds (k : ℕ) :
    2^(k+1) ≤ chooseOrder k ^ 5 * (k+1) ∧
    chooseOrder k ^ 5 * ((chooseOrder k).log2+1) ≤ 128 * 2^k := by
  let e := (k+1).log2
  have he : e < k+1 := (Nat.log2_lt (Nat.succ_ne_zero k)).mpr Nat.lt_two_pow_self
  have he' : 2^e ≤ k+1 := Nat.log2_self_le (Nat.succ_ne_zero k)
  have he'' : k+1 < 2^(e+1) := Nat.lt_log2_self
  let j := 1 + (k-e)/5
  change 2^(k+1) ≤ (2^j)^5 * (k+1) ∧ (2^j)^5 * ((2^j).log2+1) ≤ _
  rw [Nat.log2_two_pow,← pow_mul]
  constructor
  · apply le_trans _ (Nat.mul_le_mul_left _ he')
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold j
    omega
  · have hj : j+1 ≤ 2^(e+2) := by
      rw [pow_succ]
      unfold j
      omega
    apply (Nat.mul_le_mul_left _ hj).trans
    rw [← pow_add,show 128 = (2:ℕ)^7 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold j
    omega

variable {L h : ℚ}

theorem order_ratio (hh : 0 < h) (hl : h ≤ L) :
    let k := level L h
    let p : ℚ := chooseOrder k
    L ≤ p^5 * (k+1) * h ∧ p^5 * ((chooseOrder k).log2+1) * h ≤ 128*L := by
  let k := level L h
  have hd : 1 ≤ L/h := (one_le_div hh).mpr hl
  have hn : 1 ≤ ⌊L/h⌋₊ := Nat.le_floor (by simpa using hd)
  have hlo : (2:ℚ)^k ≤ L/h :=
    (show (2:ℚ)^k ≤ (⌊L/h⌋₊ : ℚ) by
      exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hn)).trans (Nat.floor_le (by linarith))
  have hhi : L/h < (2:ℚ)^(k+1) := by
    exact_mod_cast (Nat.floor_lt (by linarith : 0 ≤ L/h)).mp
      (show ⌊L/h⌋₊ < 2^(k+1) from Nat.lt_log2_self)
  obtain ⟨hlow,hhigh⟩ := order_bounds k
  constructor
  · apply (div_le_iff₀ hh).mp
    exact hhi.le.trans (by exact_mod_cast hlow)
  · apply (le_div_iff₀ hh).mp
    rw [mul_div_assoc]
    exact le_trans (by exact_mod_cast hhigh)
      (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℚ) ≤ 128))

def excess (L h : ℚ) : ℚ := 6*10^13*L / chooseOrder (level L h)

theorem excess_bound (hh : 0 < h) (hl : h ≤ L) :
    let p := chooseOrder (level L h)
    rate p * L + error p h ≤ L + excess L h := by
  let k := level L h
  let p := chooseOrder k
  have ht := order_ge_two k
  have hp : (0:ℚ) < p := by exact_mod_cast (show 0 < chooseOrder k by omega)
  have hL := hh.trans_le hl
  have hv : (p:ℚ)^5 * (p.log2+1) * h ≤ 128*L := (order_ratio hh hl).2
  have ha : error p h * p ≤ (4*10^11)*128*L := by
    calc
      _ = 4*10^11*((p:ℚ)^5*(p.log2+1)*h) := by unfold error; ring
      _ ≤ _ := by rw [mul_assoc (4*10^11:ℚ)]; gcongr
  change (1+(if 8 ≤ p then 10 else 1100)/(p:ℚ))*L + error p h ≤ L + 6*10^13*L/(p:ℚ)
  rw [add_mul,one_mul,add_assoc]
  apply add_le_add_right
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  split <;> linarith

theorem excess_fifth (hh : 0 < h) (hl : h ≤ L) :
    excess L h ^ 5 ≤ (6*10^13)^5 * h * (level L h + 1) * L^4 := by
  let k := level L h
  let p := chooseOrder k
  have ht := order_ge_two k
  have hp : (0:ℚ) < p := by exact_mod_cast (show 0 < chooseOrder k by omega)
  have hv : L ≤ (p:ℚ)^5 * (k+1) * h := (order_ratio hh hl).1
  unfold excess
  rw [div_pow,div_le_iff₀ (pow_pos hp 5)]
  calc
    _ = (6*10^13)^5 * L^4 * L := by ring
    _ ≤ (6*10^13)^5 * L^4 * ((p:ℚ)^5 * (k+1) * h) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by unfold p k; ring

end DSA.Box.Sharp

namespace DSA.Machine.Boxing
open DSA.Box DSA.Box.Sharp Turing.MultiTapeTM

/-- Elementary small-request bound. The output uses only the input
records and has additive error E with E⁵ ≤ (6·10¹³)⁵ h (k+1) L⁴.
Here k+1 is the binary length of ⌊L/h⌋. -/
theorem elementary_boxing :
    ComputableInPolyTime sharp (encList rowCode) outputCode ∧
    ∀ {n : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)),
    let L := X.peak
    let h := tallest (rows X)
    ∃ (y : Fin n → ℚ) (E : ℚ), sharp (rows X) = List.ofFn y ∧
      X.Fits (fun i => (y i : ℝ)) (↑(L+E) : ℝ) ∧ 0 ≤ E ∧
      E^5 ≤ (6*10^13)^5 * h * (Algorithm.level L h + 1) * L^4 := by
  refine ⟨sharp_time,?_⟩
  intro n hn X
  have hh := tallest_pos X
  have hl := tallest_le_peak X
  have hx := height_le_tallest X
  let h := tallest (rows X)
  let p := chooseOrder (Algorithm.level X.peak h)
  have hp : 2 ≤ p := order_ge_two _
  have hL := X.peak_pos
  have ha (t : ℚ) : amount X (List.finRange n) t ≤ X.peak := by
    have he : (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
        (by simp)
    rw [show amount X (List.finRange n) t = amount X Finset.univ.toList t from
      (he.map _).sum_eq,amount_finset]
    simpa [Instance.load] using X.load_le_peak t
  have hy := pack_bound hp hh (fun i _ => hx i) ha
  have hb : rate p * X.peak + error p h ≤ X.peak + excess X.peak h := excess_bound hh hl
  have hz : 0 ≤ excess X.peak h := by unfold excess; positivity
  refine ⟨_,_,sharp_eq X hh hx hp,?_,hz,excess_fifth hh hl⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show 0 ≤ X.peak + excess X.peak h by positivity)
  · intro i
    exact_mod_cast hy.bottom i (List.mem_finRange i)
  · intro i
    exact_mod_cast (hy.top i (List.mem_finRange i)).trans hb
  · intro i j hne hm
    exact_mod_cast hy.sep i (List.mem_finRange i) j (List.mem_finRange j) hne hm

end DSA.Machine.Boxing
