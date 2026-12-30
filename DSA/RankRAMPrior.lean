/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSwap
public import DSA.RAMRanks

@[expose] public section

/-!
# Rank scan on a sorted padded table

The prefix contains only real labels. The last real label can be
separated from the next one by arbitrarily many dummy entries.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

def labels (x : Table) (n i : ℕ) := (lane x 0 1 i).filter fun j => decide (j<n)
def rank (v : Key) (n j : ℕ) := below v (v j) (List.range n)

def prev (xs : List ℕ) := xs.getLast?.getD 0
def old (v : Key) (n : ℕ) (xs : List ℕ) := if xs = [] then 0 else rank v n (prev xs)
def charge (v : Key) (xs : List ℕ) := if xs = [] then 0 else weight v (prev xs)

def Sorted (v : Key) (x : Table) (N : ℕ) :=
  (lane x 0 1 N).Perm (List.range N) ∧ ordered v (lane x 0 1 N)

theorem rank_count (v : Key) (n j : ℕ) :
    rank v n j = ((range n).filter fun k => v k < v j).card := by
  rw [rank,below,← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp

theorem rank_bound (v : Key) (n j : ℕ) : rank v n j ≤ n := by
  rw [rank_count]
  exact (card_le_card (filter_subset _ _)).trans (card_range _).le

theorem labels_succ (x : Table) (n i : ℕ) :
    labels x n (i+1) = if x i < n then labels x n i ++ [x i] else labels x n i := by
  unfold labels
  rw [lane_add]
  by_cases h : x i < n <;> simp [lane,h]

theorem labels_zero (x : Table) (n : ℕ) : labels x n 0 = [] := rfl

theorem labels_length (x : Table) (n i : ℕ) : (labels x n i).length ≤ i := by
  simpa [labels] using List.length_filter_le (fun j => decide (j<n)) (lane x 0 1 i)

theorem tail_split (hi : i ≤ N) (x : Table) (n : ℕ) :
    ∃ ys, labels x n N = labels x n i ++ ys := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  unfold labels
  rw [lane_add,List.filter_append]
  exact ⟨_,rfl⟩

theorem prev_lt (h : labels x n i ≠ []) : prev (labels x n i) < n := by
  rw [prev,List.getLast?_eq_some_getLast h,Option.getD_some]
  exact of_decide_eq_true (List.mem_filter.mp (List.getLast_mem h)).2

theorem prev_append (xs : List ℕ) (j : ℕ) : prev (xs ++ [j]) = j := by simp [prev]

theorem Sorted.valid (h : Sorted v x N) (hi : i < N) : x i < N := by
  apply List.mem_range.mp
  apply h.1.mem_iff.mp
  have he := lane_add x 0 1 i (N-i)
  rw [Nat.add_sub_of_le hi.le,zero_add,mul_one] at he
  rw [he,show N-i = N-(i+1)+1 by omega,lane]
  simp

theorem filtered (hn : n ≤ N) :
    (List.range N).filter (fun j => decide (j<n)) = List.range n := by
  induction N,hn using Nat.le_induction with
  | base =>
    exact List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
  | succ N h ih =>
    rw [List.range_succ,List.filter_append,ih]
    simp [h.not_gt]

theorem Sorted.real (h : Sorted v x N) (hn : n ≤ N) :
    (labels x n N).Perm (List.range n) ∧ ordered v (labels x n N) :=
  ⟨(h.1.filter _).trans (by rw [filtered hn]), List.Pairwise.filter _ h.2⟩

theorem rank_jump {xs ys : List ℕ} (hh : (xs ++ j :: ys).Perm (List.range n))
    (hs : ordered v (xs ++ j :: ys)) :
    rank v n j = if xs = [] then 0 else
      if v (prev xs) < v j then xs.length else old v n xs := by
  obtain ⟨hl,hr,hcross⟩ := List.pairwise_append.mp hs
  have h₀ : below v (v j) (j::ys) = 0 := by
    apply none_below
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact le_rfl
    · exact (cons_order.mp hr).1 _ hk
  by_cases hn : xs = []
  · rw [ite_eq_left hn,rank,← count_perm _ hh,hn,List.nil_append,h₀]
  rw [ite_eq_right hn,old,ite_eq_right hn]
  have hp : prev xs ∈ xs := by
    rw [prev,List.getLast?_eq_some_getLast hn,Option.getD_some]
    exact List.getLast_mem hn
  have hm := hcross _ hp _ List.mem_cons_self
  rcases hm.eq_or_lt with he|he
  · rw [ite_eq_right (not_lt_of_ge he.ge),rank,rank,he]
  · rw [ite_eq_left he,rank,← count_perm _ hh,count_append,h₀,add_zero]
    have hle (k : ℕ) (hk : k ∈ xs) : v k ≤ v (prev xs) := by
      have hh' := List.dropLast_append_getLast hn
      rw [← hh'] at hl hk
      rw [prev,List.getLast?_eq_some_getLast hn,Option.getD_some]
      rcases List.mem_append.mp hk with hk|hk
      · exact (List.pairwise_append.mp hl).2.2 _ hk _ List.mem_cons_self
      · rw [List.mem_singleton.mp hk]
    unfold below
    rw [List.filter_eq_self.mpr (fun k hk => decide_eq_true ((hle k hk).trans_lt he))]

theorem Sorted.next (h : Sorted v x N) (hn : n ≤ N) (hi : i < N) (hj : x i < n) :
    rank v n (x i) = if labels x n i = [] then 0 else
      if v (prev (labels x n i)) < v (x i) then (labels x n i).length else old v n (labels x n i) := by
  obtain ⟨hp,hs⟩ := h.real hn
  obtain ⟨ys,he⟩ := tail_split (Nat.succ_le_of_lt hi) x n
  rw [labels_succ,ite_eq_left hj,List.append_assoc,List.singleton_append] at he
  rw [he] at hp hs
  exact rank_jump hp hs

end DSA.RAM.Sorting.Ranks
