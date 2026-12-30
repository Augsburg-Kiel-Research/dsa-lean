/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotOptimal
public import DSA.Peak

@[expose] public section

namespace DSA.Project.Pivot

open Machine Finset

variable {n : ℕ} {X : Instance (Fin n)} {A : Finset (Fin n)} {b : ℚ} {p : Params}

def row (X : Instance (Fin n)) (i : Fin n) : Row := (X.start i, X.stop i, X.height i)

def records (X : Instance (Fin n)) (A : Finset (Fin n)) :=
  ((List.finRange n).filter (fun i => decide (i ∈ A))).map (row X)

theorem all_records (X : Instance (Fin n)) : records X univ = rows X := by
  simp [records,rows_eq,row]

theorem filter_records (f : Row → Bool) {B : Finset (Fin n)}
    (h : ∀ i, i ∈ B ↔ i ∈ A ∧ f (row X i) = true) :
    (records X A).filter f = records X B := by
  simp only [records,List.filter_map,List.filter_filter]
  congr 2
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [h,and_comm]

theorem mem_records {r : Row} : r ∈ records X A ↔ ∃ i ∈ A, row X i = r := by
  simp [records]

theorem total (X : Instance (Fin n)) (A : Finset (Fin n)) (f : Row → ℚ) :
    ((records X A).map f).sum = ∑ i ∈ A, f (row X i) := by
  have he : ((List.finRange n).filter (fun i => decide (i ∈ A))).toFinset = A := by ext; simp
  rw [records,List.map_map,← List.sum_toFinset _ ((List.nodup_finRange n).filter _),he]
  rfl

theorem at_records (t : ℚ) :
    loadAt (records X A) t = ∑ i ∈ X.live t ∩ A, X.height i := by
  have he : X.live t ∩ A = A.filter fun i => X.Active i t := by ext; simp [and_comm]
  rw [loadAt,total,he,sum_filter]
  apply sum_congr rfl
  intro i _
  simp only [row,contribution,Instance.Active]
  by_cases hs : X.start i ≤ t <;> by_cases he : t < X.stop i <;> simp [hs,he]

theorem records_peak (hb : 0 ≤ b) : peak (records X A) ≤ b ↔ small X A b := by
  rw [peak,fold_max_le,List.forall_mem_map]
  constructor
  · intro h t
    by_cases hn : (X.live t ∩ A).Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image _ X.start hn
      have hh := h.2 _ (mem_records.mpr ⟨i,(mem_inter.mp hi).2,rfl⟩)
      rw [at_records] at hh
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (X.pos j).le)).trans hh
      intro j hj
      obtain ⟨ha,hj'⟩ := mem_inter.mp hj
      exact mem_inter.mpr ⟨X.mem_live.mpr ⟨hm j hj,
        (X.mem_live.mp (mem_inter.mp hi).1).1.trans_lt (X.mem_live.mp ha).2⟩,hj'⟩
    · simpa [not_nonempty_iff_eq_empty.mp hn] using hb
  · exact fun h => ⟨hb,fun r _ => (at_records _).le.trans (h r.1)⟩

end DSA.Project.Pivot
