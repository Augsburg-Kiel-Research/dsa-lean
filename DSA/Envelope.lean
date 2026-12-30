/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.AddressGrid
public import DSA.SweepSeatAddress

@[expose] public section

/-!
# Large requests on the coarsest grid

The trial uses no optimum as input. For its analysis one may take rational
envelopes even though the approximation guarantee is against arbitrary real
placements. The same envelopes support the entire comparison.
-/

namespace DSA.Parameters.Trial
open Address Reserve.Scales Time Finset

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ} (T : Trial X D H)

structure Witness (y : ι → ℚ) : Prop where
  bottom : ∀ i, 0 ≤ y i
  top : ∀ i, y i + T.envelopes.height i ≤ 1
  sep : ∀ i j, i ≠ j → X.Meet i j →
    y i + T.envelopes.height i ≤ y j ∨ y j + T.envelopes.height j ≤ y i

theorem witness (h : X.Feasible H) : ∃ y, T.Witness y := by
  classical
  obtain ⟨z,hz⟩ := h
  obtain ⟨C,y,_,hy,best⟩ := T.envelopes.rationalSearch_optimal
    (nodup_toList (univ : Finset ι)) (by simp)
  have hc := hy.mono (best _ ⟨_,T.envelope_pack hz⟩)
  exact ⟨y,fun i => by exact_mod_cast hc.bottom i,fun i => by exact_mod_cast hc.top i,
    fun i j he hm => by exact_mod_cast hc.sep i j he hm⟩

variable {T} {y : ι → ℚ} {i j : ι} {t : ℚ} {q : Ranked ι}

theorem ranked_label (hq : q ∈ T.rankedAt T.root t) :
    q.label ∈ T.root.jobs ∧ X.Active q.label t := by
  classical
  obtain ⟨hq,ht⟩ := mem_filter.mp hq
  have h := Ranked.mem_family.mp hq
  obtain ⟨U,hu,_,hj⟩ := ancestor h.2.1.node (Nat.zero_le q.depth)
  rw [level_start.mp hu] at hj
  exact ⟨hj h.2.1.job, (h.original ht).2⟩

theorem Witness.explicit (h : T.Witness y) (hi : i ∉ T.root.jobs) :
    ∃ u, Reserves D 0 (y i) (T.rounded.height i) u :=
  reserve T.large (Nat.zero_le _) (h.bottom i) (le_of_not_gt fun h' => hi ((T.flexible i).mpr h'))
    (h.top i)

theorem Witness.reservations (h : T.Witness y) :
    ∃ a : ι → Fixed D, ∀ i ∉ T.root.jobs, Reserves D 0 (y i) (T.rounded.height i) (a i) := by
  classical
  have h' (i : ι) : ∃ u, i ∉ T.root.jobs → Reserves D 0 (y i) (T.rounded.height i) u := by
    by_cases hm : i ∈ T.root.jobs
    · exact ⟨(0,0), fun hn => (hn hm).elim⟩
    obtain ⟨u,hu⟩ := h.explicit hm
    exact ⟨u,fun _ => hu⟩
  exact Classical.axiomOfChoice h'

theorem Witness.fixed (h : T.Witness y) (hne : i ≠ j) (hm : X.Meet i j)
    {l r : ℕ} {u v : Fixed D}
    (hu : Reserves D l (y i) (T.rounded.height i) u)
    (hv : Reserves D r (y j) (T.rounded.height j) v) :
    ok (D := D) (.inr u) (.inr v) := by
  rcases h.sep i j hne hm with h₁ | h₂
  · exact Or.inl (mul_le_mul_of_nonneg_left (hu.right.trans (h₁.trans hv.left)) (main_pos D).le)
  · exact Or.inr (Or.inl (mul_le_mul_of_nonneg_left
      (hv.right.trans (h₂.trans hu.left)) (main_pos D).le))

/-- The used portion of a shared cell has positive width outside every
simultaneous large envelope. A single such point suffices for compatibility. -/
def FreePoint (T : Trial X D H) (y : ι → ℚ) (t : ℚ) (c : Cell D) : Prop :=
  ∃ x, bottom c ≤ x ∧ x < bottom c + cellWidth c ∧
    ∀ i ∉ T.root.jobs, X.Active i t → x < y i ∨ y i + T.envelopes.height i ≤ x

theorem FreePoint.ok_large {c : Cell D} (h : T.FreePoint y t c)
    {u : Fixed D} (hu : Reserves D 0 (y i) (T.rounded.height i) u)
    (hi : i ∉ T.root.jobs) (ht : X.Active i t) : ok (D := D) (.inr u) (.inl (some c)) := by
  by_cases he : cut u.2 ≤ bottom c
  · exact Or.inl (mul_le_mul_of_nonneg_left he (main_pos D).le)
  by_cases hg : bottom c + cellWidth c ≤ cut u.1
  · exact Or.inr (Or.inl (mul_le_mul_of_nonneg_left hg (main_pos D).le))
  obtain ⟨hl,hr⟩ := covers T.large hu.lower_grid hu.upper_grid c (Nat.zero_le _)
    (not_le.mp hg) (not_le.mp he)
  obtain ⟨x,hx,hx',free⟩ := h
  rcases free i hi ht with a | b
  · exact (a.not_ge (hu.left.trans (hl.trans hx))).elim
  · exact (hx'.not_ge (hr.trans (hu.right.trans b))).elim

theorem Witness.free_home (h : T.Witness y) (hq : q ∈ T.rankedAt T.root t)
    {c : Cell D} {x : ℚ} (hl : Address.bottom c ≤ x) (hr : x < Address.bottom c + cellWidth c)
    (hx : y q.label ≤ x) (hx' : x < y q.label + T.envelopes.height q.label) :
    T.FreePoint y t c := by
  refine ⟨x,hl,hr,?_⟩
  intro i hi ht
  have hh := ranked_label hq
  have he : i ≠ q.label := fun e => hi (e.symm ▸ hh.1)
  exact (h.sep _ _ he (X.meet_of_active ht hh.2)).symm.imp
    (fun h => hx'.trans_le h) (fun h => h.trans hx)

/-- The remaining ranked comparison need only certify a free part of
each used cell and keep every explicit reservation inside its envelope.
The large requests can then all be added at once. -/
theorem Witness.add_large (h : T.Witness y) (g : Ranked ι → Choice D)
    (eligible : ∀ q ∈ Ranked.family T.envelopes (markSize D) (error D) T.root (stages D),
      legal (T.rounded.height q.label) (g q))
    (pair : ∀ t ∈ T.root.times, ∀ q ∈ T.rankedAt T.root t,
      ∀ r ∈ T.rankedAt T.root t, q ≠ r → ok (g q) (g r))
    (cost : ∀ t ∈ T.root.times, ∀ c : Shared D,
      (∑ q ∈ T.rankedAt T.root t, if g q = .inl c then T.rounded.height q.label else 0) ≤
        rankedLimit c)
    (inside : ∀ t ∈ T.root.times, ∀ q ∈ T.rankedAt T.root t, ∀ u, g q = .inr u →
      ∃ j, Reserves D j (y q.label) (T.rounded.height q.label) u)
    (free : ∀ t ∈ T.root.times, ∀ q ∈ T.rankedAt T.root t,
      ∀ c, g q = .inl (some c) → T.FreePoint y t c) :
    ∃ a, T.GridPlacement g a := by
  obtain ⟨a,ha⟩ := h.reservations
  refine ⟨fun i => .inr (a i),eligible,pair,cost,fun i hi => (ha i hi).eligible,
    fun _ _ _ => by simp,?_,?_⟩
  · intro t _ i hi k hk hne ht ht'
    exact h.fixed hne (X.meet_of_active ht ht') (ha i hi) (ha k hk)
  · intro t ht i hi hact q hq
    rcases he : g q with (_|c)|u
    · exact ok_symm (ok_out T.large _)
    · exact (free t ht q hq c he).ok_large (ha i hi) hi hact
    · obtain ⟨j,hj⟩ := inside t ht q hq u he
      obtain ⟨hmem,ht'⟩ := ranked_label hq
      have hne : i ≠ q.label := fun e => hi (e.symm ▸ hmem)
      exact h.fixed hne (X.meet_of_active hact ht') (ha i hi) hj

end DSA.Parameters.Trial
