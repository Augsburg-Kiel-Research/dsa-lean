/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinLaminar
public import DSA.JoinPivotTape

@[expose] public section

/-!
# A nested side, with a special case for an empty opposite side

Compute downward addresses by summing the heights of the
ancestors. If the right side is empty the preliminary central
stack already suffices and the program achieves height L.
-/

namespace DSA.Join.Pivot.Downward
open Machine Finset Sparse
open Machine.Boxing (Item item itemCode)
open scoped Classical

def ancestor (t : ℚ) (i j : Item) :=
  decide (j.1.2.1 ≤ t) && decide (j.1.1 ≤ i.1.1) && decide (i.1.2.1 ≤ j.1.2.1) &&
    (decide (j.1.1 < i.1.1) || decide (i.1.2.1 < j.1.2.1) || decide (j.2 < i.2))

def downward (t H : ℚ) (xs : List Item) (i : Item) :=
  H - ((xs.filter (ancestor t i)).map fun j => j.1.2.2).sum - i.1.2.2

def answer (t H : ℚ) (xs : List Item) (a : Table) (i : Item) :=
  if i.1.2.1 ≤ t then downward t H xs i else Sparse.read a i

def extend (t H c : ℚ) (xs : List Item) (cs : Table) :=
  xs.map (answer t H xs (pass (straight c) t H true cs xs))

def emptyRight (t : ℚ) (xs : List Item) := (xs.filter (along t true)).isEmpty

def run (p : ℚ × ℚ × List Row) :=
  let t := p.1
  let c := p.2.1
  let L := peak p.2.2
  let xs := p.2.2.zipIdx
  if emptyRight t xs then extend t L c xs (initial t xs)
  else extend t (L + 4*width L c + 5*c) c xs (center t (width L c) xs)

variable {n : ℕ} {X : Instance (Fin n)} {t H c : ℚ} {y : Fin n → ℚ} {cs : Table}

def source (X : Instance (Fin n)) := (rows X).zipIdx

theorem ancestor_iff (i j : Fin n) :
    ancestor t (item X Naming.label i) (item X Naming.label j) ↔ j ∈ higher X t i := by
  simp only [ancestor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_iff]
  change ((X.stop j ≤ t ∧ X.start j ≤ X.start i) ∧ X.stop i ≤ X.stop j) ∧
    ((X.start j < X.start i ∨ X.stop i < X.stop j) ∨ Naming.label j < Naming.label i) ↔ _
  rw [higher,mem_filter,left,Above,Contains,rank,rank]
  simp only [Prod.Lex.toLex_lt_toLex,nesting,toLex_inj,Prod.mk.injEq,neg_lt_neg_iff,
    neg_inj]
  grind

theorem downward_eq (i : Fin n) :
    downward t H (source X) (item X Naming.label i) = down X t H i := by
  rw [downward,source,input_items,List.filter_map,List.map_map,← List.sum_toFinset _
    ((List.nodup_finRange _).filter _),down,mass]
  congr 2
  apply sum_congr _ (fun j _ => rfl)
  ext j
  simp only [List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,
    Function.comp_apply,ancestor_iff]

theorem empty_iff : emptyRight t (source X) ↔ side X t true = ∅ := by
  rw [emptyRight,source,input_items,List.filter_map,List.isEmpty_iff,eq_empty_iff_forall_notMem]
  simp [item,along,right]
  exact forall_congr' (fun _ => decide_eq_false_iff_not.trans not_lt)

theorem central_read {ι : Type} [Fintype ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {y : ι → ℚ} {t : ℚ} {a : Table} {i : ι}
    (h : Stored X tag (X.live t ∪ side X t true) y a) (hi : i ∈ X.live t) :
    Sparse.read a (item X tag i) = y i := read_spec h (mem_union_left _ hi)

theorem final_read {ι : Type} [Fintype ι] {X : Instance ι} {tag : ι ↪ ℕ}
    {y : ι → ℚ} {t : ℚ} {a : Table} {i : ι}
    (h : Stored X tag (X.live t ∪ side X t true) y a) (hi : i ∈ side X t true) :
    Sparse.read a (item X tag i) = y i := read_spec h (mem_union_right _ hi)

theorem extend_spec (hy : Stack X t H y)
    (hl : Extension X t H y false (down X t H))
    (hr : Support X t H y true (straight c))
    (hs : Stored X Naming.label (X.live t) y cs) :
    packed X H (extend t H c (source X) cs) := by
  obtain ⟨z,hz,hu,hc⟩ := pass_spec hr hs (full n)
  refine ⟨_,?_,combine_fit hy hl hu⟩
  let a := pass (straight c) t H true cs (source X)
  have he : source X = (List.finRange n).map (item X Naming.label) := input_items X
  rw [← he] at hz
  change Stored X Naming.label _ z a at hz
  change (source X).map (answer t H (source X) a) = List.ofFn _
  conv_lhs => arg 2; rw [he,List.finRange]
  rw [List.map_ofFn,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply,answer,show (item X Naming.label i).1.2.1 = X.stop i from rfl]
  rcases split X t i with hi|hi|hi
  · rw [ite_eq_right (X.mem_live.mp hi).2.not_ge,ite_eq_left hi,
      central_read hz hi,hc _ hi]
  · rw [ite_eq_left (left.mp hi),ite_eq_right (outside hi),ite_eq_left hi,downward_eq]
  · have hn : i ∉ side X t false := fun h => opposite h hi ⟨X.valid _,X.valid _⟩
    rw [ite_eq_right (fun h => hn (left.mpr h)),ite_eq_right (outside hi),ite_eq_right hn,
      final_read hz hi]

theorem run_spec (hl : Laminar X (side X t false)) (hc : 0 < c)
    (hr : ∀ i ∈ side X t true, X.height i = c) :
    packed X (if side X t true = ∅ then X.peak else X.peak+4*width X.peak c+5*c)
      (run (t,c,rows X)) := by
  simp only [run,peak_eq]
  rw [show (rows X).zipIdx = source X from rfl]
  by_cases hn : side X t true = ∅
  · rw [ite_eq_left hn,ite_eq_left (empty_iff.mpr hn)]
    apply extend_spec (y := old X t) (stack (rank_inj _ _) le_rfl _)
    · apply laminar_pass hl (D := 0) le_rfl (by simp)
      intro i hi j hj
      rw [add_zero]
      exact left_prefix ((last_lt X i).le.trans (left.mp hi)) hj
    · exact covered_support hc hr (D := -c) (by linarith) (by simp [hn])
    · rw [source,input_items,initial_spec (full _)]
      exact cells_stored (full _) _
  · rw [ite_eq_right hn,ite_eq_right (empty_iff.not.mpr hn)]
    obtain ⟨hw,hu,_⟩ := width_ok X.peak_nonneg hc
    have hs : Stored X Naming.label (X.live t) (position X t (bucket X t (width X.peak c)))
        (center t (width X.peak c) (source X)) := by
      rw [source,input_items]
      exact center_spec (full n)
    refine extend_spec (stack (rank_inj _ _) (by linarith) _) ?_ ?_ hs
    · exact laminar_pass hl (D := 2*width X.peak c) (by linarith) (by linarith)
        (fun i hi j hj => bucket_prefix hw ((last_lt X i).le.trans (left.mp hi)) hj)
    · exact covered_support hc hr (D := (range (count X (width X.peak c))).card*(2*c))
        (by linarith [count_bound X hw hc hu])
        (fun i hi => groups_cover hc (Or.inl (right.mp hi).le) _ (bucket_bound hw))

end DSA.Join.Pivot.Downward
