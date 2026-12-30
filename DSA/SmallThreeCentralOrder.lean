/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallThreeMachine
public import DSA.JoinOutsideTape

@[expose] public section

/-!
# Height control with one distinguished slot

The outside classes are boxed together at height six. All original
central requests retain their true heights. The width for packing
the resulting instance is computed from an upper bound on its peak,
so queries can share the same parameters.
-/
namespace DSA.Machine.Boxing.Fine.Three.Central
open DSA.Join.Pivot DSA.Join.Pivot.Sparse
open DSA.Box.Fine.Three (Class accuracy order_ge_two excess excess_bound excess_square groups)
open DSA.Box.Algorithm (level Good Trays)
open Layers (Cells encode container Agrees)
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def span (L : ℚ) := DSA.Join.Pivot.width (L+excess L) 6
def error (L : ℚ) := excess L + 4*span L + 30

variable {L : ℚ}

theorem allowance (hl : 1 ≤ L) :
    0 ≤ excess L ∧ L + excess L ≤ 75001*L := by
  have hp : (2:ℚ) ≤ accuracy (level L 1) := by exact_mod_cast order_ge_two (level L 1)
  have he : excess L ≤ 75000*L := by
    unfold excess
    rw [div_le_iff₀ (by linarith : 0 < (accuracy (level L 1):ℚ))]
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ L by linarith)]
  exact ⟨by have : 0 ≤ L := by linarith
            unfold excess;positivity,by linarith⟩

theorem span_ok (hl : 1 ≤ L) :
    0 < span L ∧ (L+excess L)*6 ≤ (span L)^2 ∧ span L ^ 2 ≤ 1000000*L := by
  obtain ⟨he,hf⟩ := allowance hl
  obtain ⟨ha,hb,hc⟩ := width_ok (by linarith : 0 ≤ L+excess L) (by norm_num : (0:ℚ) < 6)
  refine ⟨ha,hb,?_⟩
  change (span L - 6)^2 ≤ _ at hc
  linarith [sq_nonneg (span L-12)]

theorem error_bound (hl : 1 ≤ L) : 0 ≤ error L ∧
    error L ^ 2 ≤ 250000^2 * L * (level L 1 + 1) := by
  obtain ⟨hw,_,hw'⟩ := span_ok hl
  have he := (allowance hl).1
  unfold error
  refine ⟨by positivity,?_⟩
  have h₁ : (4*span L+30)^2 ≤ 33000000*L := by linarith [sq_nonneg (4*span L-30)]
  have h₂ : L ≤ L*((level L 1:ℚ)+1) := le_mul_of_one_le_right
    (by linarith) (by simp)
  linarith [excess_square hl,sq_nonneg (excess L-(4*span L+30))]

variable {n : ℕ} {X : Instance (Fin n)} {t : ℚ}

def trays (X : Instance (Fin n)) (t : ℚ) :=
  groups X (accuracy (level X.peak 1)) (Outside.omitted X t)

theorem trays_spec (hx : ∀ i, ¬X.Active i t → Class (X.height i)) :
    Box.Fine.Bound X 6 (rest X t).toList (trays X t)
      (Box.Fine.factor (accuracy (level X.peak 1)))
      (3 * Box.Fine.Three.fee (accuracy (level X.peak 1))) := by
  have hp := Outside.omitted_perm X t
  have hn := hp.nodup_iff.mpr (Finset.nodup_toList _)
  have hm (i) (hi : i ∈ Outside.omitted X t) := hx i ((Outside.mem_omitted i).mp hi)
  have hg := Box.Fine.Three.groups_spec (order_ge_two (level X.peak 1)) hn hm
  refine ⟨⟨hg.good.perm.trans hp,hg.good.nonempty,hg.good.inside⟩,?_⟩
  intro u
  have he : Box.amount X (Outside.omitted X t) u = Box.amount X (rest X t).toList u :=
    (hp.map _).sum_eq
  rw [← he]
  exact hg.load u

theorem joint_peak (hl : 1 ≤ X.peak)
    (hx : ∀ i, ¬X.Active i t → Class (X.height i)) :
    (joint X t (trays X t) (by norm_num : (0:ℚ)<6)).peak ≤ X.peak + excess X.peak := by
  apply Instance.peak_le
  intro u
  exact (joint_load X t _ (by norm_num : (0:ℚ)<6)
    (by unfold Box.Fine.factor;exact le_add_of_nonneg_right (by positivity))
    (trays_spec hx) u).trans (excess_bound hl)

end DSA.Machine.Boxing.Fine.Three.Central
