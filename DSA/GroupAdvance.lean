/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCall
public import DSA.SweepWeightedDispatch

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

open DSA.Machine.Boxing.Outer (Answer combine)
variable [DecidableEq ι] {r : ℕ} {tag : ι ↪ ℕ}

variable [Fintype ι] {c : Call ι} {rs ys zs : List ι} {gs : List (List ι)} {t : Table ι}

theorem advance (tag : ι ↪ ℕ) (u : Assumptions X τ) (h : Ready X τ (r+1) A c)
    (hc : Cut X A c.lo c.hi τ m) (hr : rs.Sublist ys) (hy : ys.Sublist c.todo)
    (hz : zs.Sublist c.todo) (hd : Disjoint ys.toFinset zs.toFinset)
    (he : ys.toFinset ∪ zs.toFinset = c.todo.toFinset) (hlen : ys.length + zs.length = c.todo.length)
    (hn : ∀ i ∈ zs, ¬X.Active i m) (hg : ∀ s ∈ gs, s.Sublist ys)
    (hf : Family X τ ys.toFinset rs.toFinset (labels gs))
    (hs : ∑ i ∈ rs.toFinset, X.height i ≤ 7*τ^2)
    (hp : Applied X c.domain A rs.toFinset τ c.count c.row {m} t.count t.row) :
    Advances X tag τ r A c (dispatch X tag c m rs gs t zs) := by
  let B := A ∪ rs.toFinset
  have ha : Disjoint A rs.toFinset :=
    h.fresh.mono_right (hf.subset.trans (by rw [← he]; exact subset_union_left))
  have hnr := hr.nodup (hy.nodup h.records)
  have he' : Disjoint B zs.toFinset := by
    refine disjoint_union_left.mpr ⟨?_,hd.mono_left hf.subset⟩
    exact h.fresh.mono_right (by rw [← he];exact subset_union_right)
  have hl := left_child (a := c.lo) hc.2.1
  have hu := right_child (b := c.hi) hc.1
  have hw := row_limit u.peak u.small ⟨m,hc.1.le,hc.2.1⟩ h.limit hp
  have hzs := hz.nodup h.records
  refine ⟨B,?_,?_,step_size tag h hc hr hy hlen ha hp,?_⟩
  · exact ⟨hc.1,hzs.filter _,he'.mono_right (by
      intro i hi; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1),
      left_complete (c := c) (m := m) h hz hn,h.tracks.send ha hnr hl.subset hc.1 hp.old,hp.child _ hl,hw,
      hc.depth h.valid u.pos u.small hl ha hs (Or.inl rfl) h.depth⟩
  · exact ⟨hc.2.1,hzs.filter _,he'.mono_right (by
      intro i hi; exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1),
      right_complete (c := c) (m := m) h hz,h.tracks.send ha hnr hu.subset hc.2.1 hp.old,hp.child _ hu,hw,
      hc.depth h.valid u.pos u.small hu ha hs (Or.inr rfl) h.depth⟩
  · intro y z hleft hright
    obtain ⟨hdis,heq⟩ := partitioned (firstSide X m) zs
    have hcov (s : ℚ) : c.domain s ↔ span c.lo m s ∨ span m c.hi s := by
      constructor
      · intro h
        exact (lt_or_ge s m).imp (fun hl => ⟨h.1,hl⟩) (fun hr => ⟨hr,h.2⟩)
      · exact fun h => h.elim (hl.subset s) (hu.subset s)
    have hjoin := Solved.join hleft hright List.filter_sublist List.filter_sublist
      hdis heq hp.bound hcov (fun _ hl' hu' => hl'.2.not_ge hu'.1)
    exact hjoin.prepend hnr hg hf hy hz hd he u.pos h.complete hp

theorem split_spec (tag : ι ↪ ℕ) (u : Assumptions X τ) (h : Ready X τ (r+1) A c) :
    Advances X tag τ r A c (split X tag τ c) := by
  let m := pivot X c.lo c.hi τ c.past
  have hc : Cut X A c.lo c.hi τ m := pivot_spec h.valid u.pos h.proper h.tracks
  let p := active X m
  let ys := c.todo.filter p
  let zs := c.todo.filter (fun i => !p i)
  have hh : ∀ i ∈ ys, X.Active i m := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hn : ∀ i ∈ zs, ¬X.Active i m := by
    intro i hi ha
    have he := (List.mem_filter.mp hi).2
    simp [p,active,ha] at he
  obtain ⟨hd,he⟩ := partitioned p c.todo
  have hlen : ys.length + zs.length = c.todo.length := by
    simpa [ys,zs] using (List.filter_append_perm p c.todo).length_eq
  have hbatch := cohort_spec tag u.pos u.small u.peak u.tiny (h.records.filter p) hh
  generalize hs : splitCohort X tag τ (c.todo.filter p) = w at hbatch
  obtain ⟨rs,gs⟩ := w
  obtain ⟨hr,hg,hf,hw⟩ := hbatch
  have hdis : Disjoint A rs.toFinset :=
    h.fresh.mono_right (hf.subset.trans (by rw [← he]; exact subset_union_left))
  have hp := stack_spec h.valid u.pos u.small u.peak u.tiny hc h.tracks
    (hr.nodup (h.records.filter p)) hdis hw (fun i hi => hh i (hr.subset hi))
  unfold split
  simp only [show active X (pivot X c.lo c.hi τ c.past) = p from rfl,hs]
  exact advance tag u h hc hr List.filter_sublist List.filter_sublist hd he hlen hn hg hf hw hp

end DSA.RAM.Grouping
