/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotCode

@[expose] public section

namespace DSA.Project.Pivot

open Machine Finset

variable {n : ℕ} {X : Instance (Fin n)} {A : Finset (Fin n)} {b : ℚ} {p : Params}

open Machine.Boxing

theorem cuts_unique (rs : List Row) (η b : ℚ) : (cuts rs η b).Nodup := by
  apply List.Nodup.filter
  rw [ends,ordered_eq]
  exact sort_nodup _ _

theorem any_cross (cs : List ℚ) (i : Fin n) (p : Params) :
    (cs.any fun c => crosses p.η c (row X i)) = true ↔ i ∈ ignored X p cs.toFinset := by
  simp only [List.any_eq_true,crosses,decide_eq_true_eq,ignored,mem_biUnion,
    List.mem_toFinset,crossing,mem_filter,mem_univ,true_and]
  rfl

theorem target_code (cs : List ℚ) (h : cs.Nodup) (x : ℚ) (p : Params) :
    (rows X).filter (keep cs p.η p.h x) =
      records X (target X p cs.toFinset (part cs.toFinset x)) := by
  rw [← all_records]
  apply filter_records
  intro i
  simp only [target,mem_medium,mem_univ,true_and,keep,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',← Bool.not_eq_true,any_cross,index_eq h]
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((p.h < X.height i ∧ X.height i ≤ p.η) ∧ _) ∧
    part cs.toFinset (X.start i) = _
  tauto

theorem test_spec (X : Instance (Fin n)) (p : Params) :
    test (rows X) p.η p.h p.b p.q = true ↔ passes X p (boundaries X p) := by
  let cs := cuts (rows X) p.η p.b
  have hc : cs.Nodup := cuts_unique ..
  have hl (x : ℚ) : (select ((rows X).filter (keep cs p.η p.h x)) p.b).length ≤ p.q ↔
      ∃ T : Finset ℚ, T.card ≤ p.q ∧
        adequate X (target X p (boundaries X p) (part (boundaries X p) x)) T p.b := by
    rw [target_code cs hc x p]
    exact select_spec p.bp.le _
  simp only [test,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h k
    by_cases hn : (target X p (boundaries X p) k).Nonempty
    · obtain ⟨i,hi⟩ := hn
      have hk := (mem_medium.mp hi).2.2.2
      rw [← hk]
      apply (hl _).mp
      have hr : row X i ∈ rows X := by
        rw [← all_records]
        exact mem_records.mpr ⟨i,mem_univ _,rfl⟩
      exact h (row X i) hr
    · exact ⟨∅,by simp,fun t => by simpa [not_nonempty_iff_eq_empty.mp hn,missed] using p.bp.le⟩
  · exact fun h r _ => (hl _).mpr (h _)

theorem certifies {y : Fin n → ℝ} {H : ℝ} (hf : X.Fits y H)
    (ht : test (rows X) p.η p.h p.b p.q = true) : Nonempty (Partition X p y) :=
  partition (boundaries_light X p) ((test_spec X p).mp ht) hf

theorem accepts (T : Finset ℚ) (hq : T.card ≤ p.q)
    (ht : ∀ i, p.h < X.height i → X.height i ≤ p.η → hit X T i) :
    test (rows X) p.η p.h p.b p.q = true :=
  (test_spec X p).mpr (global T hq ht)

end DSA.Project.Pivot
