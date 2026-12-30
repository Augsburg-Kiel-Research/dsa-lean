/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatBounds
public import DSA.Address

@[expose] public section

/-!
# The comparison on the concrete address grid

Each cell, including overflow, has its own index. Private reservations
use two cuts. The estimates on the ranked placement allow for every
subsequent change of load, including the final integral box rounding.
-/

namespace DSA.Parameters.Trial
open Finset Reserve.Scales DSA.Time DSA.Sweep.Seats DSA.Address

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H)

theorem finest_le (hd : 1024 ≤ D) (c : Cell D) : w (base D) (D+1) ≤ cellWidth c :=
  w_anti (base_pos hd) (Nat.le_of_lt_succ c.1.isLt)

theorem below_coarse (hd : 1024 ≤ D) : tau D ^ 18 < band (base D) 0 :=
  (box_band hd).trans_le (mul_le_mul_of_nonneg_left
    (w_anti (base_pos hd) (Nat.zero_le _)) (by positivity))

theorem shared_box (hd : 1024 ≤ D) {h : ℚ} (hh : h ≤ tau D ^ 18) (c : Shared D) :
    legal h (.inl c) := by
  cases c with
  | none => exact hh.trans_lt (below_coarse hd)
  | some c => exact hh.trans ((box_smallest hd).trans
      (mul_le_mul_of_nonneg_left (finest_le hd c) (by unfold β; positivity)))

theorem shared_tiny (hd : 1024 ≤ D) : sharedOnly D (shared D) legal := by
  intro h j _ hh hl
  cases j with
  | inl c =>
    exact ⟨number D c,congrArg Sum.inl ((number D).symm_apply_apply c)⟩
  | inr u =>
    exact ((hh.trans (tiny_box hd)).trans_lt (box_band hd)).not_ge hl.1 |>.elim

theorem ok_cell (D : ℕ) (d : Fin (Fintype.card (Shared D))) :
    ok (shared D d) (shared D d) :=
  Or.inr (Or.inr ⟨_,rfl,rfl⟩)

theorem box_choice (hd : 1024 ≤ D) (d : Fin (Fintype.card (Shared D))) :
    legal (tau D ^ 18) (shared D d) := shared_box hd le_rfl _

/-- Load limits after rounding the gap groups, before restoration. -/
def rankedLimit : Shared D → ℚ
  | none => 37 / D
  | some c => (1 + error D / 8) * cellWidth c

def roundingCost (D : ℕ) : ℚ :=
  10 * Fintype.card (Shared D) * tau D + (1 + (Fintype.card (Shared D):ℚ)) * tau D ^ 18

theorem ranked_limit (hd : 1024 ≤ D) (d : Fin (Fintype.card (Shared D))) {v : ℚ}
    (hv : v ≤ rankedLimit ((number D).symm d)) :
    v + (if out D = d then 5/(2*D:ℚ) else 0) + roundingCost D ≤
      budget ((number D).symm d) := by
  have hc : roundingCost D ≤ error D * w (base D) (D+1) / 50 :=
    box_slack hd (by rw [shared_count]; exact destinations_pos _ _) (shared_count D).le
  obtain ⟨c,rfl⟩ := (number D).surjective d
  rw [Equiv.symm_apply_apply] at hv ⊢
  cases c with
  | none =>
    rw [ite_eq_left (show out D = number D none from rfl)]
    exact (finish_overflow hd hv hc).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  | some c =>
    have hn : out D ≠ number D (some c) := (number D).injective.ne (by simp)
    rw [ite_eq_right hn,add_zero]
    exact finish_cell hd (finest_le hd c) hv hc

variable (g : Ranked ι → Choice D) (a : ι → Choice D)

/-- The large requests remain unchanged. The other members are exactly
the real and virtual requests of the marked comparison. -/
structure GridPlacement : Prop where
  eligible : ∀ q ∈ Ranked.family T.envelopes (markSize D) (error D) T.root (stages D),
    legal (T.rounded.height q.label) (g q)
  compatible : ∀ t ∈ T.root.times, ∀ q ∈ T.rankedAt T.root t,
    ∀ r ∈ T.rankedAt T.root t, q ≠ r → ok (g q) (g r)
  ranked_budget : ∀ t ∈ T.root.times, ∀ c : Shared D,
    (∑ q ∈ T.rankedAt T.root t, if g q = .inl c then T.rounded.height q.label else 0) ≤
      rankedLimit c
  large : ∀ i ∉ T.root.jobs, legal (T.rounded.height i) (a i)
  explicit : ∀ i ∉ T.root.jobs, ∀ c, a i ≠ .inl c
  large_pair : ∀ t ∈ T.root.times, ∀ i ∉ T.root.jobs, ∀ k ∉ T.root.jobs, i ≠ k →
    X.Active i t → X.Active k t → ok (a i) (a k)
  large_ranked : ∀ t ∈ T.root.times, ∀ i ∉ T.root.jobs, X.Active i t →
    ∀ q ∈ T.rankedAt T.root t, ok (a i) (g q)

variable {T g a}

theorem GridPlacement.placement (h : T.GridPlacement g a) :
    T.RankedPlacement T.root g legal ok (shared D (out D)) := by
  rw [shared_out]
  refine ⟨h.eligible,h.compatible,?_,fun i hi => (T.flexible i).mp hi,
    ok_out T.large,fun _ => ok_symm (ok_out T.large _)⟩
  intro u j hu ht hl
  obtain ⟨d,rfl⟩ := shared_tiny T.large _ _ hu ht hl
  exact ⟨ok_cell D d,fun _ _ hv => shared_box T.large (hv.trans (tiny_box T.large)) _⟩

theorem GridPlacement.large_supplied (h : T.GridPlacement g a)
    {t : ℚ} (ht : t ∈ T.root.times) {i : ι} (hi : i ∉ T.root.jobs) (ha : X.Active i t)
    {j : Choice D} (hj : T.suppliedBy T.root g (shared D) (out D) t j) : ok (a i) j := by
  rcases hj with rfl | ⟨q,hq,rfl⟩
  · rw [shared_out]
    exact ok_symm (ok_out T.large _)
  · exact h.large_ranked t ht i hi ha q hq

end DSA.Parameters.Trial
