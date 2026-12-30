/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveScoreWidth

/-!
# Reserve estimates on the full route

Induct over the remaining depths of the route, allowing the set of
surviving requests to change after each frame. The excluded width
estimate is deterministic. The two score families supply every other
numerical comparison used in the reserve queue.
-/

@[expose] public section

namespace DSA.Parameters.Trial.Witness
open Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} (h : T.Witness y) (z : Coins ι D) {t : ℚ}

theorem estimates_segment (ht : t ∈ T.root.times) (hr : T.ReserveTests y z t)
    (keep : Ranked ι → Bool) (d n : ℕ) (hn : d+n ≤ stages D) :
    h.Estimates (T.gridState y z t d) keep
      ((List.range' d n).map fun i => T.frame y z i t) := by
  induction n generalizing d keep with
  | zero => exact True.intro
  | succ n ih =>
    rw [List.range'_succ,List.map_cons,Estimates]
    refine ⟨T.exclusion y z t (by omega),h.frame_widths z keep ht hr (by omega),?_⟩
    have hh := ih (T.remain y (T.frame y z d t) (T.gridState y z t d) keep) (d+1) (by omega)
    rw [gridState_succ] at hh
    exact hh

theorem estimates_of_tests (ht : t ∈ T.root.times) (hr : T.ReserveTests y z t) :
    h.Estimates (T.blank y) h.kept (T.route y z t) := by
  rw [route,List.range_eq_range']
  exact h.estimates_segment z ht hr h.kept 0 (stages D) (by omega)

end DSA.Parameters.Trial.Witness
