/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallOrder
public import DSA.BoxChoiceTape

@[expose] public section

/-!
# Small requests with exponent 3/11

The load L is the peak of the instance and h is its largest height.
For k the binary length of floor(L/h), the rational output has additive
error E satisfying E¹¹ ≤ (10²⁷)¹¹ h³ k¹² L⁸.
-/
namespace DSA.Box.Fine
open DSA.Machine.Boxing (tallest_pos tallest_le_peak height_le_tallest)
open DSA.Box.Sharp (tallest)
open DSA.Box.Algorithm (level)

variable {n : ℕ}

def solution (X : Instance (Fin n)) : Fin n → ℚ :=
  let h := tallest (DSA.Machine.rows X)
  let q := chooseOrder (level X.peak h)
  pack X q h (List.finRange n)

theorem sharp_boxing [Nonempty (Fin n)] (X : Instance (Fin n)) :
    let L := X.peak
    let h := tallest (DSA.Machine.rows X)
    let E := excess L h
    X.Fits (fun i => (solution X i : ℝ)) (↑(L+E) : ℝ) ∧ 0 ≤ E ∧
      E^11 ≤ (10^27)^11 * h^3 * (level L h + 1)^12 * L^8 := by
  have hh := tallest_pos X
  have hl := tallest_le_peak X
  have hx := height_le_tallest X
  let h := tallest (DSA.Machine.rows X)
  let q := chooseOrder (level X.peak h)
  have hq : 2 ≤ q := order_ge_two _
  have hL := X.peak_pos
  have ha (t : ℚ) : amount X (List.finRange n) t ≤ X.peak := by
    have he : (List.finRange n).Perm (Finset.univ : Finset (Fin n)).toList :=
      (List.perm_ext_iff_of_nodup (List.nodup_finRange _) (Finset.nodup_toList _)).mpr
        (by simp)
    rw [show amount X (List.finRange n) t = amount X Finset.univ.toList t from
      (he.map _).sum_eq,amount_finset]
    simpa [Instance.load] using X.load_le_peak t
  have hy := pack_bound hq hh (List.nodup_finRange _) (fun i _ => hx i) ha
  have hb : (1+54/(q:ℚ)^3)*X.peak + error q h ≤ X.peak + excess X.peak h := excess_bound hh hl
  have hz : 0 ≤ excess X.peak h := by unfold excess; positivity
  refine ⟨?_,hz,excess_eleventh hh hl⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact_mod_cast (show 0 ≤ X.peak + excess X.peak h by positivity)
  · intro i
    exact_mod_cast hy.bottom i (List.mem_finRange i)
  · intro i
    exact_mod_cast (hy.top i (List.mem_finRange i)).trans hb
  · intro i j hne hm
    exact_mod_cast hy.sep i (List.mem_finRange i) j (List.mem_finRange j) hne hm

end DSA.Box.Fine
