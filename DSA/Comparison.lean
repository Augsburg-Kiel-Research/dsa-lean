/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ComparisonPlan
public import DSA.SearchSize

@[expose] public section

/-!
# From the numerical estimates on the sampled grids to the approximation

Fix the coins for every row and period. The reserve estimates bound the
omitted widths and the deviations of the survival tests. The band estimate
bounds the requests still at home in the intermediate height range.
Together these suffice for an accepting sweep at every feasible guess.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H ε : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {q : Ranked ι}

namespace Witness
variable (h : T.Witness y) (z : Coins ι D)

noncomputable def remaining (t : ℚ) : Finset (Ranked ι) :=
  (T.staying (h.remote z) t).filter fun q => h.kept q

structure Good : Prop where
  widths : ∀ t ∈ T.root.times, h.Estimates (T.blank y) h.kept (T.route y z t)
  bands : ∀ t ∈ T.root.times, T.BandsBounded y (finalGrid T y z t) (h.remaining z t)

variable {h z}

theorem Good.valid (hg : h.Good z) (hq : q ∈ h.remote z) : T.ValidWeights q (h.shares z q) := by
  have hh := T.sampled (h.remote_sub z hq)
  obtain ⟨hk,hn⟩ := (h.remote_iff z hh).mp hq
  have ht := T.ranked_time hh
  exact (hg.widths _ ht).valid (t := ⟨_,ht⟩) (first := T.initialIndex) rfl
    (T.blank_value y) (T.route_slot y z _) (T.route_length y z _).le hh hk hn

theorem Good.budget (hg : h.Good z) (ht : t ∈ T.root.times) (c : Shared D) :
    T.placedMass (T.staying (h.remote z) t) (h.decisionAtHome z) c +
      T.transferMass (T.activePart (h.remote z) t) (h.shares z) c ≤ fractionalLimit c := by
  have hh : T.staying (h.remote z) t ⊆ T.rankedAt T.root t := fun _ h => (mem_staying.mp h).1
  have he := hg.widths t ht
  rw [h.transfer_eq]
  cases c with
  | none =>
    have ho := he.overflow (t := ⟨_,ht⟩) (first := T.initialIndex) rfl
      (T.blank_value y) (T.route_slot y z _) (T.route_length y z _).le
    exact (add_le_add (h.home_overflow h.kept_spec hh
      (fun _ hm => h.home_spec z (hh hm)) (hg.bands t ht)) ho).trans (overflow_limit T.large)
  | some c =>
    apply le_trans (add_le_add (home_cell (keep := h.kept)
      (fun _ hm => h.home_spec z (hh hm)) c) le_rfl)
    exact he.capacity (t := ⟨_,ht⟩) (first := T.initialIndex) rfl
      (T.blank_value y) (T.route_slot y z _) (T.route_length y z _).le
      ((filter_subset _ _).trans hh)
      (fun _ hm => h.home_survives z (mem_filter.mp hm).1 (mem_filter.mp hm).2) c

theorem Good.grid (hg : h.Good z) : ∃ b v, T.GridPlacement b v := by
  refine h.assemble (finalGrid T y z) (h.remote_sub z) (fun _ hm => hg.valid hm)
    (fun t _ => h.count_shares z t) (h.decisionAtHome z) ?_ ?_ ?_ ?_
    (fun _ ht => hg.budget ht)
  · intro q hq _
    exact (h.home_spec z (T.sampled hq)).eligible hq
  · intro t _ q hq u he
    have hh := h.home_spec z (mem_staying.mp hq).1
    rw [he] at hh
    exact (hh.at_home (by simp)).2
  · intro t _ q hq c he
    have hh := h.home_spec z (mem_staying.mp hq).1
    rw [he] at hh
    exact (hh.at_home (by simp)).2.2
  · intro t _ q hq c hp
    rw [h.shares_eq z (activePart_mem.mp hq).2] at hp
    obtain ⟨hl,hc,x,hx,hs⟩ := h.transfer_free (T.route_slot y z t) hp.ne'
    refine ⟨hl,hc,x,hx,fun r hr u he => ?_⟩
    have hh := h.home_spec z (mem_staying.mp hr).1
    rw [he] at hh
    exact hs r (mem_staying.mp hr).1 (h.home_survives z hr (hh.at_home (by simp)).1)

end Witness

/-- The coins enter the comparison only. They are never supplied to
the search, which uses the input and the height guess. -/
def DrawsExist (X : Instance ι) (D : ℕ) :=
  ∀ (H : ℚ) (T : Trial X D H) (y : ι → ℚ) (h : T.Witness y), ∃ z, h.Good z

theorem ranked_of_draws (hd : DrawsExist X (Sweep.D ε)) : RankedComparison X ε := by
  intro H T hh
  obtain ⟨y,h⟩ := T.witness hh
  obtain ⟨_,hg⟩ := hd H T y h
  exact hg.grid

theorem search_from_draws [Nonempty ι] (hε : 0 < ε) (hd : DrawsExist X (Sweep.D ε))
    (make : ℚ → Sweep.Trial ι)
    (hp : ∀ H (T : Trial X (Sweep.D ε) H), T.Prepared (make H)) :
    (∃ C y, Sweep.search X ε (error (Sweep.D ε)) (tau (Sweep.D ε)) make = some (C, y) ∧
      X.Approx (1+ε) (fun i => (y i : ℝ)) C) ∧
    ∑ i ∈ range (Sweep.lastTrial (Fintype.card ι) (Sweep.D ε) + 1),
      extensions (make (Sweep.guess X (Sweep.D ε) i)) ≤
      Machine.budget (searchExponent+1) 2 1025 (Rounding.accuracy ε) (Fintype.card ι) :=
  ⟨search_from_ranked X hε make hp (ranked_of_draws hd),all_guesses hε make hp⟩

end DSA.Parameters.Trial
