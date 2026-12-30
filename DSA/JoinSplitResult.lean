/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplitRows
public import DSA.JoinSplitGrid

@[expose] public section

/-!
# Exact optima and placements on the replicated records
-/
namespace DSA.Join.BatchPair.SplitCode
open Batch Machine

variable {n : ℕ} {Y : Instance (Fin n)} {p : Params} {r : Fin n → Fin p.Q}
    (hr : Compatible Y p r) {e : Fin p.Q → ℕ} {c : Caps}

theorem exact_result (he : e ≤ initial (Code.queues hr)) (hc : Spells hr c e)
    (hy : Y.peak = 1) :
    let w := solve (Code.source Y p r,c) (Batch.budget (bound (Code.numbers p)))
    ∃ x : Copies.Copy (tag (Code.queues hr)) e → ℚ,
      w.2 = (sequence hr e).map x ∧
      (state (Code.queues hr) e).Fits (fun i => (x i:ℝ)) w.1 ∧
      (w.1:ℝ) = opt (state (Code.queues hr) e) := by
  let R := Code.queues hr
  let V := instanceOf hr e
  let K := bound (Code.numbers p)
  let w := Code.sweep (z p) (Machine.rows V) (Batch.budget K)
  have hi : (V.scale (z p)⁻¹ (inv_pos.mpr (z_pos p))).Integral
      (ticks R e ∘ perm hr e) := fun i => integral_state R he (perm hr e i)
  have hk : ⌈(V.scale (z p)⁻¹ (inv_pos.mpr (z_pos p))).peak⌉₊ ≤ K :=
    (Nat.ceil_mono (Reduction.relabel_peak (integer R e) (perm hr e))).trans
      (integer_bound R hy (Nat.le_ceil (1/p.a)) e)
  obtain ⟨hf,ho⟩ := exact_grid V (z_pos p) hi hk (limit_pos p)
  let a (i : Fin (sequence hr e).length) := Code.read (z p) w i.val
  let x := a ∘ (perm hr e).symm
  have hh : (state R e).Fits (fun i => (x i:ℝ)) (Code.height (z p) w) :=
    Code.unlabel (Y := state R e) (e := perm hr e) hf
  unfold solve
  simp only [table_eq hr he hc (padded p)]
  refine ⟨x,?_,hh,ho.trans ?_⟩
  · change (List.range (Machine.rows V).length).map (Code.read (z p) w) = _
    have hl : (Machine.rows V).length = (sequence hr e).length := List.length_ofFn
    rw [hl]
    conv => rhs; rw [← List.ofFn_get (sequence hr e),List.map_ofFn]
    apply List.ext_getElem (by simp)
    intro i hi hj
    have hu : i < (sequence hr e).length := by simpa using hi
    have hv := (perm hr e).symm_apply_apply ⟨i,hu⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,Function.comp_apply]
    change Code.read (z p) w i = a ((perm hr e).symm ((perm hr e) ⟨i,hu⟩))
    rw [hv]
  · obtain ⟨_,hu⟩ := opt_feasible (state R e)
    exact le_antisymm (opt_le ⟨_,Reduction.relabel_fits (perm hr e) hu⟩)
      ((opt_le ⟨_,hh⟩).trans_eq ho)

end DSA.Join.BatchPair.SplitCode
