/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotTape
public import DSA.ChangeStab

@[expose] public section

/-!
# Computing a minimum set of stabbing slots

The pivot algorithm handles arbitrary duplicate records. At zero
tolerance every missed interval violates the load test at its start.
Consequently the length of the result is the minimum number of
stabbing slots, and hence the maximum number of disjoint intervals.
-/

namespace DSA.Batch.Change.Stabbing
open Finset Machine Project
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem select_time : ComputableInPolyTime
    (fun rs : List Machine.Row => (Pivot.select rs 0).length) Pivot.rsCode encUnary :=
  (length encRat).comp (Pivot.select_time.comp
    ((id' (encIn := Pivot.rsCode)).prod (const 0)))

theorem zero_iff {n : ℕ} (X : Instance (Fin n)) (T : Finset ℚ) :
    Pivot.adequate X univ T 0 ↔
      ∀ i ∈ rows X, ∃ t ∈ T, i.1 ≤ t ∧ t < i.2.1 := by
  classical
  constructor
  · intro h r hr
    obtain ⟨i,_,rfl⟩ := Pivot.mem_records.mp ((Pivot.all_records X).symm ▸ hr)
    change Pivot.hit X T i
    by_contra hn
    have hi : i ∈ X.live (X.start i) ∩ Pivot.missed X univ T :=
      mem_inter.mpr ⟨X.mem_live.mpr (X.active_start _),mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    exact (X.pos i).not_ge ((single_le_sum (fun j _ => (X.pos j).le) hi).trans (h _))
  · intro h t
    have he : Pivot.missed X univ T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      apply (mem_filter.mp hi).2
      have hr : Pivot.row X i ∈ rows X := by
        rw [← Pivot.all_records]
        exact Pivot.mem_records.mpr ⟨i,mem_univ _,rfl⟩
      exact h _ hr
    simp [he]

theorem select_iff (rs : List Machine.Row) (hv : ∀ i ∈ rs, i.1 < i.2.1 ∧ i.2.2 = 1) (q : ℕ) :
    (Pivot.select rs 0).length ≤ q ↔
      ∃ T : Finset ℚ, T.card ≤ q ∧ ∀ i ∈ rs, ∃ t ∈ T, i.1 ≤ t ∧ t < i.2.1 := by
  let X : Instance (Fin rs.length) :=
    ⟨fun i => (rs.get i).1,fun i => (rs.get i).2.1,fun i => (rs.get i).2.2,
      fun i => (hv _ (List.get_mem rs i)).1,
      fun i => (hv _ (List.get_mem rs i)).2.symm ▸ zero_lt_one⟩
  have he : rows X = rs := List.ofFn_get rs
  have hh := Pivot.select_spec (X := X) (A := univ) (b := 0) le_rfl q
  simp only [Pivot.all_records,zero_iff,he] at hh
  exact hh

end DSA.Batch.Change.Stabbing
