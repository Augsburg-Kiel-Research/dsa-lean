/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueStage
public import DSA.BoxMachineHull

@[expose] public section

/-!
# Windows of the surviving requests

Only cells containing a surviving request are needed in the reduction.
Replace such a cell by the hull of the surviving requests in it. The
counters are constant on the hull. Distinct hulls are disjoint.
-/

namespace DSA.Queue.Layer
open Machine.Boxing Machine.Boxing.Layers Finset

def children (P : Plan) (xs : Chain) (z : ℕ × ℕ) :=
  (next P xs).filter fun i => decide (cell P xs i = z)

def hull (cs : Chain) : Item := ((lo cs,hi cs,1),0)

def window (P : Plan) (xs : Chain) (i : Item) :=
  hull (children P xs (cell P xs i))

variable {P : Plan} {xs : Chain} {i j : Item} {z : ℕ × ℕ}

theorem min_mem (l : List ℚ) (u : ℚ) : l.foldl min u = u ∨ l.foldl min u ∈ l := by
  induction l generalizing u with
  | nil => exact .inl rfl
  | cons v l ih =>
    rw [List.foldl_cons]
    rcases ih (min u v) with h | h
    · rw [h]
      rcases le_total u v with h | h
      · exact .inl (min_eq_left h)
      · exact .inr (List.mem_cons.mpr (.inl (min_eq_right h)))
    exact .inr (List.mem_cons_of_mem _ h)

theorem max_mem (l : List ℚ) (u : ℚ) : l.foldl max u = u ∨ l.foldl max u ∈ l := by
  induction l generalizing u with
  | nil => exact .inl rfl
  | cons v l ih =>
    rw [List.foldl_cons]
    rcases ih (max u v) with h | h
    · rw [h]
      rcases le_total u v with h | h
      · exact .inr (List.mem_cons.mpr (.inl (max_eq_right h)))
      · exact .inl (max_eq_left h)
    exact .inr (List.mem_cons_of_mem _ h)

theorem le_min_fold (l : List ℚ) (u a : ℚ) :
    a ≤ l.foldl min u ↔ a ≤ u ∧ ∀ x ∈ l, a ≤ x := by
  induction l generalizing u with
  | nil => simp
  | cons x l ih => simp [ih,le_min_iff,and_assoc]

theorem hull_mem (h : i ∈ xs) : Includes (hull xs) i := by
  have ha := ((le_min_fold (xs.map start) ((xs.map start).headD 0) _).mp le_rfl).2 _
    (show start i ∈ xs.map start from List.mem_map_of_mem h)
  have hb := ((Machine.fold_max_le (xs.map stop) ((xs.map stop).headD 1) _).mp le_rfl).2 _
    (show stop i ∈ xs.map stop from List.mem_map_of_mem h)
  exact ⟨ha,hb⟩

theorem hull_lo (h : i ∈ xs) : ∃ j ∈ xs, start j = start (hull xs) := by
  apply (List.mem_map (f := start)).mp
  rcases min_mem (xs.map start) ((xs.map start).headD 0) with he | he
  · change (xs.map start).foldl min _ ∈ _
    rw [he]
    cases xs with
    | nil => contradiction
    | cons j ys => simp
  exact he

theorem hull_hi (h : i ∈ xs) : ∃ j ∈ xs, stop j = stop (hull xs) := by
  apply (List.mem_map (f := stop)).mp
  rcases max_mem (xs.map stop) ((xs.map stop).headD 1) with he | he
  · change (xs.map stop).foldl max _ ∈ _
    rw [he]
    cases xs with
    | nil => contradiction
    | cons j ys => simp
  exact he

@[simp] theorem mem_children :
    i ∈ children P xs z ↔ i ∈ next P xs ∧ cell P xs i = z := by simp [children]

theorem child_self (hi : i ∈ next P xs) : i ∈ children P xs (cell P xs i) :=
  mem_children.mpr ⟨hi,rfl⟩

theorem win_mem (hi : i ∈ next P xs) : Includes (window P xs i) i :=
  hull_mem (child_self hi)

theorem win_valid (hs : Sound xs) (hi : i ∈ next P xs) :
    start (window P xs i) < stop (window P xs i) :=
  (win_mem hi).1.trans_lt ((hs _ ((next_sub _ _).subset hi)).trans_le (win_mem hi).2)

theorem win_start (hi : i ∈ next P xs) :
    ∃ j ∈ xs, start j = start (window P xs i) := by
  obtain ⟨j,hj,he⟩ := hull_lo (child_self hi)
  exact ⟨j,(next_sub _ _).subset (mem_children.mp hj).1,he⟩

theorem win_cell (hi : i ∈ next P xs) : cell P xs (window P xs i) = cell P xs i := by
  obtain ⟨j,hj,he⟩ := hull_lo (child_self hi)
  have hs : start (window P xs i) = start j := he.symm
  unfold cell init
  rw [hs]
  exact (mem_children.mp hj).2

theorem win_const (hi : i ∈ next P xs) :
    cell P xs (window P xs i) = fin (selection P xs) (clocks P xs) (b P) (window P xs i) := by
  obtain ⟨j,hj,he⟩ := hull_hi (child_self hi)
  obtain ⟨hg,hc⟩ := mem_children.mp hj
  have hs : stop (window P xs i) = stop j := he.symm
  rw [win_cell hi,← hc,fin,hs]
  exact (mem_remain.mp hg).2

theorem win_eq (hi : i ∈ next P xs) (hj : j ∈ next P xs)
    (ht : Touch (window P xs i) (window P xs j)) : window P xs i = window P xs j := by
  have he : cell P xs (window P xs i) = cell P xs (window P xs j) :=
    same_touch (win_const hi) (win_const hj) ht
  rw [win_cell hi,win_cell hj] at he
  rw [window,window,he]

theorem win_touch (hi : i ∈ next P xs) (hj : j ∈ next P xs) (ht : Touch i j) :
    window P xs i = window P xs j := by
  apply win_eq hi hj
  exact ⟨(win_mem hi).1.trans_lt (ht.1.trans_le (win_mem hj).2),
    (win_mem hj).1.trans_lt (ht.2.trans_le (win_mem hi).2)⟩

theorem win_partial (hs : Sound xs) (hi : i ∈ next P xs) :
    (partials (lengthy P xs) (window P xs i)).length < b P :=
  partial_bound (win_valid hs hi) (b_pos P) (win_const hi)

end DSA.Queue.Layer
