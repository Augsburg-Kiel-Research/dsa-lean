/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotRows
public import DSA.BoxMachineMarks

@[expose] public section

namespace DSA.Project.Pivot

open Machine Finset

variable {n : ℕ} {X : Instance (Fin n)} {A : Finset (Fin n)} {b : ℚ} {p : Params}

open Machine.Boxing

def inGap (m : List ℚ) (x : ℚ) (r : Row) :=
  decide (x ≤ r.1) && m.all fun t => decide (r.2.1 ≤ t)

def step (rs : List Row) (b : ℚ) (m : List ℚ) (x : ℚ) :=
  if peak (rs.filter (inGap m x)) ≤ b then m else x::m

def select (rs : List Row) (b : ℚ) :=
  (ordered (rs.map Prod.fst)).reverse.foldl (step rs b) []

theorem step_spec (hb : 0 ≤ b) : implements (step (records X A) b) X A b := by
  intro m x
  have he : ((records X A).filter (inGap m x)) = records X (gap X A m.toFinset x) := by
    refine filter_records _ (fun i => ?_)
    simp only [gap,mem_filter,inGap,Bool.and_eq_true,List.all_eq_true,List.mem_toFinset,decide_eq_true_eq]
    rfl
  unfold step
  rw [he]
  split <;> rename_i h
  · exact (ite_eq_left ((records_peak hb).mp h)).symm
  · exact (ite_eq_right (mt (records_peak hb).mpr h)).symm

theorem select_spec (hb : 0 ≤ b) (q : ℕ) :
    (select (records X A) b).length ≤ q ↔
      ∃ T : Finset ℚ, T.card ≤ q ∧ adequate X A T b := by
  unfold select
  rw [ordered_eq]
  refine minimum (step_spec hb) hb (pairwise_sort _ _) ?_ q
  exact fun i hi => mem_sort _ |>.mpr (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨_,mem_records.mpr ⟨i,hi,rfl⟩,rfl⟩))

def crosses (η c : ℚ) (r : Row) :=
  decide (r.2.2 ≤ η ∧ r.1 < c ∧ c < r.2.1)

def weight (rs : List Row) (η c : ℚ) :=
  ((rs.filter (crosses η c)).map (fun r => r.2.2)).sum

def ends (rs : List Row) := ordered (rs.map Prod.fst ++ rs.map (fun r => r.2.1))

def cuts (rs : List Row) (η b : ℚ) :=
  (ends rs).filter fun c => decide (weight rs η c ≤ b)

def index (cs : List ℚ) (t : ℚ) := (cs.filter fun u => decide (u ≤ t)).length

def keep (cs : List ℚ) (η h x : ℚ) (r : Row) :=
  decide (h < r.2.2 ∧ r.2.2 ≤ η) && !(cs.any fun c => crosses η c r) &&
    decide (index cs r.1 = index cs x)

def test (rs : List Row) (η h b : ℚ) (q : ℕ) :=
  let cs := cuts rs η b
  rs.all fun r => decide ((select (rs.filter (keep cs η h r.1)) b).length ≤ q)

def boundaries (X : Instance (Fin n)) (p : Params) :=
  (cuts (rows X) p.η p.b).toFinset

theorem weight_eq (X : Instance (Fin n)) (p : Params) (c : ℚ) :
    weight (rows X) p.η c = ∑ i ∈ crossing X p c, X.height i := by
  have he : (records X univ).filter (crosses p.η c) = records X (crossing X p c) := by
    refine filter_records _ (fun i => ?_)
    simp only [crosses,crossing,mem_filter,decide_eq_true_eq]
    rfl
  rw [weight,← all_records,he,total]
  rfl

theorem boundaries_light (X : Instance (Fin n)) (p : Params) : light X p (boundaries X p) := by
  intro c hc
  rw [← weight_eq]
  exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hc)).2

theorem mem_boundary {c : ℚ} : c ∈ boundaries X p ↔
    ((∃ i, X.start i = c) ∨ ∃ i, X.stop i = c) ∧
    ∑ i ∈ crossing X p c, X.height i ≤ p.b := by
  simp only [boundaries,cuts,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,weight_eq]
  simp [ends,ordered_eq,rows]

theorem index_eq {cs : List ℚ} (h : cs.Nodup) (t : ℚ) :
    index cs t = part cs.toFinset t := by
  unfold index part
  rw [← List.toFinset_card_of_nodup (h.filter _)]
  congr 1
  ext
  simp

end DSA.Project.Pivot
