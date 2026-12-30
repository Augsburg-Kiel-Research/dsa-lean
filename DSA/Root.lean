/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeChanges
public import DSA.SweepSeatScale
public import DSA.ReserveScales

@[expose] public section

/-!
# Elementary time slots and the root of the comparison

Each elementary slot is named by its left endpoint. The largest
endpoint is excluded. Empty intermediate slots are retained.
-/
namespace DSA.Instance
open Finset
variable {ι : Type} [Fintype ι] (X : Instance ι)

def endpoints := (univ.image X.start) ∪ (univ.image X.stop)

def elementary := X.endpoints.filter fun t => ∃ j, t < X.stop j

theorem elementary_card : X.elementary.card ≤ 2 * Fintype.card ι := by
  rw [two_mul, ← card_univ]
  exact (card_filter_le _ _).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le card_image_le))

theorem start_elementary (i : ι) : X.start i ∈ X.elementary :=
  mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem X.start (mem_univ i)),i,X.valid i⟩

theorem sample {t : ℚ} {i : ι} (hi : X.Active i t) :
    ∃ r ∈ X.elementary, r ≤ t ∧ ∀ j, X.Active j r ↔ X.Active j t := by
  let P := X.endpoints.filter fun r => r ≤ t
  have hn : P.Nonempty := ⟨X.start i,mem_filter.mpr
    ⟨(mem_filter.mp (X.start_elementary i)).1,hi.1⟩⟩
  let r := P.max' hn
  obtain ⟨hr,hl⟩ := mem_filter.mp (max'_mem P hn)
  refine ⟨r,mem_filter.mpr ⟨hr,i,hl.trans_lt hi.2⟩,hl,fun j => ⟨?_,?_⟩⟩
  · intro hj
    refine ⟨hj.1.trans hl,lt_of_not_ge fun h => ?_⟩
    exact hj.2.not_ge (le_max' P _ (mem_filter.mpr
      ⟨mem_union_right _ (mem_image_of_mem X.stop (mem_univ j)),h⟩))
  · intro hj
    exact ⟨le_max' P _ (mem_filter.mpr
      ⟨(mem_filter.mp (X.start_elementary j)).1,hj.1⟩),hl.trans_lt hj.2⟩

theorem live_sample (t : ℚ) :
    X.live t = ∅ ∨ ∃ r ∈ X.elementary, X.live r = X.live t := by
  by_cases hn : (X.live t).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨r,hr,_,h⟩ := X.sample (X.mem_live.mp hi)
    exact Or.inr ⟨r,hr,Finset.ext fun j => by rw [X.mem_live,X.mem_live,h]⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

end DSA.Instance

namespace DSA.Parameters.Trial
open Finset Time Reserve.Scales
variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H)

/-- Large requests go directly on the coarsest grid. -/
def root : Node ι :=
  ⟨X.elementary,univ.filter fun i => T.rounded.height i < band (base D) 0⟩

@[simp] theorem flexible (i : ι) :
    i ∈ T.root.jobs ↔ T.rounded.height i < band (base D) 0 := by simp [root]

theorem root_starts (i : ι) (_hi : i ∈ T.root.jobs) : X.start i ∈ T.root.times :=
  X.start_elementary i

theorem owner {i : ι} (hi : i ∈ T.root.jobs) :
    ∃ d < stages D, ∃ U, Owner T.envelopes (markSize D) (error D) T.root i d U :=
  owner_exists (stages_pos T.large) (T.envelope_limit T.root) T.root_starts _ hi

theorem root_load (t : ℚ) :
    ∑ q ∈ T.rankedAt T.root t, T.envelopes.height q.label ≤ 1 := by
  classical
  apply ranked_load (X := T.envelopes) (t := t) (p := stages D) (α := markSize D) (a := error D)
    T.root_starts (T.envelope_limit T.root)
  · intro q hq
    exact Ranked.mem_family.mp (mem_filter.mp hq).1
  · intro q hq
    exact (mem_filter.mp hq).2

theorem root_changes {s : ℚ} {U : Node ι}
    (Q : Finset (Ranked ι))
    (valid : ∀ q ∈ Q, Ranked.Valid T.envelopes (markSize D) (error D) T.root (stages D) q)
    (node : ∀ q ∈ Q, q.node = U)
    (touch : ∀ q ∈ Q, ∃ t, InUnit (marks T.envelopes (markSize D) U) s t ∧
        q.Active T.envelopes t)
    {z : ℕ → ℚ} (hz : Monotone z) (inside : ∀ i, z i ∈ T.root.times) (n : ℕ) :
    ∑ i ∈ range n, ∑ q ∈ Q, switch T.envelopes q (z i) (z (i+1)) ≤
      6*(1+2*(base D : ℚ)) := by
  have hp := stages_pos T.large
  have hD := T.large
  have hh : D ≤ stages D := Nat.le_self_pow (by decide : 6 ≠ 0) D
  have hf : 2*markSize D ≤ 1 := by
    rw [markSize,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact_mod_cast (show 2 ≤ stages D by omega)
  apply (rank_changes (X := T.envelopes) T.root_starts (T.envelope_limit T.root) (markSize_pos hD) hf
    (error_pos hD) Q valid node touch hz inside n).trans
  simp [error]

end DSA.Parameters.Trial
