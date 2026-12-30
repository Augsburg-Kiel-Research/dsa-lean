/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveRowGeometry

/-!
# Periods in the actual comparison tree

Lookup of the unique node containing a slot is total. After the slot
falls on a mark and has no further child, the singleton is used for
bookkeeping and later scales perform no draw. A child lies entirely in
one period of each row, and a surviving request lies in one period of
its home row at every depth up to its rank.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H)

noncomputable def copies (d : ℕ) :=
  level T.envelopes (markSize D) (error D) T.root d

def hasCopy (d : ℕ) (t : ℚ) : Prop := ∃ U ∈ T.copies d, t ∈ U.times

noncomputable def copyAt (d : ℕ) (t : ℚ) : Node ι := by
  classical
  exact if h : T.hasCopy d t then h.choose else ⟨{t},∅⟩

theorem in_copy (d : ℕ) (t : ℚ) : t ∈ (T.copyAt d t).times := by
  unfold copyAt
  split
  · rename_i h
    exact h.choose_spec.2
  · exact mem_singleton_self _

variable {T} {d : ℕ} {s t : ℚ} {U : Node ι} {q : Ranked ι} {y : ι → ℚ}

theorem copyAt_eq (hu : U ∈ T.copies d) (ht : t ∈ U.times) : T.copyAt d t = U := by
  have he : T.hasCopy d t := ⟨U,hu,ht⟩
  rw [copyAt,dite_eq_left he]
  exact level_unique he.choose_spec.1 hu he.choose_spec.2 ht

theorem same_parent_copy (h : s ∈ (T.copyAt (d+1) t).times) :
    (T.hasCopy d s ↔ T.hasCopy d t) ∧ T.copyAt d s = T.copyAt d t ∧
      T.position d s = T.position d t := by
  by_cases hn : T.hasCopy (d+1) t
  · rw [copyAt,dite_eq_left hn] at h
    obtain ⟨V,hv,hc⟩ := level_next.mp hn.choose_spec.1
    have hs := (child_step hc).times h
    have ht := (child_step hc).times hn.choose_spec.2
    exact ⟨iff_of_true ⟨V,hv,hs⟩ ⟨V,hv,ht⟩,
      (copyAt_eq hv hs).trans (copyAt_eq hv ht).symm,
      (axis_eq hv hs).trans ((branch_coord hc h hn.choose_spec.2).trans (axis_eq hv ht).symm)⟩
  · simp [copyAt,hn] at h
    subst s
    exact ⟨Iff.rfl,rfl,rfl⟩

/-- Classify positions by the half-open interval of cuts containing
them. The definition also handles the first and last incomplete period. -/
noncomputable def samePeriod (r : RowId D) (b c : ℤ) : Prop :=
  ∀ k, Boundary.cut ((serial D).symm r) k ≤ b ↔ Boundary.cut ((serial D).symm r) k ≤ c

noncomputable def period (T : Trial X D H) (d : ℕ) (t : ℚ) (r : RowId D) : Finset ℚ := by
  classical
  exact (T.copyAt d t).times.filter fun s => samePeriod r (T.position d s) (T.position d t)

theorem mem_period {r : RowId D} :
    s ∈ T.period d t r ↔ s ∈ (T.copyAt d t).times ∧
      samePeriod r (T.position d s) (T.position d t) := by
  classical
  exact mem_filter

theorem period_eq {r : RowId D} (he : T.copyAt d s = T.copyAt d t)
    (hp : samePeriod r (T.position d s) (T.position d t)) :
    T.period d s r = T.period d t r := by
  ext u
  rw [mem_period,mem_period,he]
  refine and_congr_right (fun _ => ?_)
  exact ⟨fun h k => (h k).trans (hp k),fun h k => (h k).trans (hp k).symm⟩

theorem inside_period (h : s ∈ (T.copyAt (d+1) t).times) (r : RowId D) :
    s ∈ T.period d t r := by
  obtain ⟨_,he,hp⟩ := same_parent_copy h
  exact mem_period.mpr ⟨he ▸ T.in_copy d s,by rw [hp]; exact fun _ => Iff.rfl⟩

theorem active_copy (hq : q ∈ T.rankedAt T.root s) (hr : q ∈ T.rankedAt T.root t)
    (hd : d ≤ q.depth) :
    T.hasCopy d s ∧ T.hasCopy d t ∧ T.copyAt d s = T.copyAt d t := by
  obtain ⟨hv,hs⟩ := ranked_valid hq
  obtain ⟨U,hu,hsub,_⟩ := ancestor hv.2.1.node hd
  have h₁ := hsub (hv.original hs).1
  have h₂ := hsub (hv.original (ranked_valid hr).2).1
  exact ⟨⟨U,hu,h₁⟩,⟨U,hu,h₂⟩,(copyAt_eq hu h₁).trans (copyAt_eq hu h₂).symm⟩

theorem home_period {h : T.Witness y} (hn : ¬crosses h q)
    (hq : q ∈ T.rankedAt T.root s) (hr : q ∈ T.rankedAt T.root t)
    (hd : d ≤ q.depth) : T.period d s (serial D (h.home q.label)) =
      T.period d t (serial D (h.home q.label)) := by
  apply period_eq (active_copy hq hr hd).2.2
  intro k
  rw [Equiv.symm_apply_apply]
  have hs := (ranked_valid hq).2
  have ht := (ranked_valid hr).2
  exact ⟨fun hl => le_of_not_gt (fun hg => hn ⟨d,hd,t,s,k,ht,hs,hg,hl⟩),
    fun hl => le_of_not_gt (fun hg => hn ⟨d,hd,s,t,k,hs,ht,hg,hl⟩)⟩

end DSA.Parameters.Trial
