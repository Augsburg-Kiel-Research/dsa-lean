/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Queue
public import DSA.BoxMachineColor

@[expose] public section

/-!
# Longest chains of strictly nested intervals

This implementation of the common-slot cover uses containment levels.
A longest chain is found in one pass over the requests in descending
start order. The table stores one best chain per first request.
-/

namespace DSA.Queue
open Machine.Boxing

abbrev Chain := List Item
abbrev Table := List Chain

def Nested (i j : Item) : Prop := i.1.1 < j.1.1 ∧ j.1.2.1 < i.1.2.1

instance (i j : Item) : Decidable (Nested i j) := by unfold Nested; infer_instance

variable {i j k : Item} {xs ys c d : Chain} {ts : Table}

theorem Nested.trans (h : Nested i j) (g : Nested j k) : Nested i k :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

instance : Std.Irrefl Nested where
  irrefl _ h := h.1.false

def best (ts : Table) :=
  (ts.mergeSort (fun c d => decide (d.length ≤ c.length))).headD []

theorem best_spec (ts : Table) :
    (best ts = [] ∨ best ts ∈ ts) ∧ ∀ c ∈ ts, c.length ≤ (best ts).length := by
  let f := fun c d : Chain => decide (d.length ≤ c.length)
  have he := List.mergeSort_perm ts f
  have hp : (ts.mergeSort f).Pairwise (fun c d => d.length ≤ c.length) := by
    refine List.Pairwise.imp (R := fun c d => f c d = true)
      (fun {_ _} h => of_decide_eq_true h) (List.pairwise_mergeSort ?_ ?_ ts)
    · intro a b c h g
      exact decide_eq_true ((of_decide_eq_true g).trans (of_decide_eq_true h))
    · intro a b
      simp [f,le_total]
  unfold best
  change ((ts.mergeSort f).headD [] = [] ∨ (ts.mergeSort f).headD [] ∈ ts) ∧
    ∀ c ∈ ts, c.length ≤ ((ts.mergeSort f).headD []).length
  generalize ts.mergeSort f = l at he hp ⊢
  cases l with
  | nil =>
    refine ⟨Or.inl rfl,fun c h => ?_⟩
    exact False.elim (List.not_mem_nil (he.mem_iff.mpr h))
  | cons a l =>
    refine ⟨Or.inr (he.mem_iff.mp (List.mem_cons_self ..)),fun c h => ?_⟩
    rcases List.mem_cons.mp (he.mem_iff.mpr h) with rfl | hm
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 c hm

def inside (i : Item) (c : Chain) := c.all fun j => decide (Nested i j)

theorem inside_iff : inside i c ↔ ∀ j ∈ c, Nested i j := by simp [inside]

def inner (i : Item) (ts : Table) := best (ts.filter (inside i))

def extend (ts : Table) (i : Item) := (i :: inner i ts) :: ts

def table (xs : Chain) := xs.reverse.foldl extend []

theorem table_cons (i : Item) (xs : Chain) : table (i :: xs) = extend (table xs) i := by
  simp [table]

def Valid (xs : Chain) (ts : Table) :=
  ∀ c ∈ ts, c.Pairwise Nested ∧ c ⊆ xs

theorem Valid.inner_spec (h : Valid xs ts) (i : Item) :
    (inner i ts).Pairwise Nested ∧ inner i ts ⊆ xs ∧ ∀ j ∈ inner i ts, Nested i j := by
  rcases (best_spec (ts.filter (inside i))).1 with he | hm
  · rw [inner,he]
    simp
  obtain ⟨ha,hb⟩ := List.mem_filter.mp hm
  exact ⟨(h _ ha).1,(h _ ha).2,inside_iff.mp hb⟩

theorem table_valid (xs : Chain) : Valid xs (table xs) := by
  induction xs with
  | nil => simp [Valid,table]
  | cons i xs ih =>
    rw [table_cons,extend]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · obtain ⟨hg,hs,hk⟩ := ih.inner_spec i
      exact ⟨List.pairwise_cons.mpr ⟨hk,hg⟩,List.cons_subset_cons _ hs⟩
    exact ⟨(ih _ hm).1,List.Subset.trans (ih _ hm).2 (List.subset_cons_of_subset _ (List.Subset.refl _))⟩

def Complete (xs : Chain) (ts : Table) :=
  ∀ i c, (i::c).Pairwise Nested → i::c ⊆ xs →
    ∃ d, i::d ∈ ts ∧ c.length ≤ d.length

theorem Complete.inner_ge (h : Complete xs ts) (hv : Valid xs ts) (hc : c.Pairwise Nested)
    (hs : c ⊆ xs) (hi : ∀ j ∈ c, Nested i j) : c.length ≤ (inner i ts).length := by
  cases c with
  | nil => exact Nat.zero_le _
  | cons j ys =>
    obtain ⟨zs,hm,hz⟩ := h j ys hc hs
    have hg : (j::zs).Pairwise Nested := by
      exact (hv _ hm).1
    have hji := hi _ (List.mem_cons_self ..)
    have hin : inside i (j::zs) := by
      apply inside_iff.mpr
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hji
      exact hji.trans ((List.pairwise_cons.mp hg).1 k hk)
    exact (Nat.succ_le_succ hz).trans ((best_spec _).2 _
      (List.mem_filter.mpr ⟨hm,hin⟩))

theorem table_complete (ho : xs.Pairwise (fun i j => i.1.1 ≤ j.1.1)) :
    Complete xs (table xs) := by
  induction xs with
  | nil =>
    intro i c _ h
    exact False.elim (List.not_mem_nil (h (List.mem_cons_self ..)))
  | cons i xs ih =>
    rw [table_cons,extend]
    obtain ⟨hl,ho⟩ := List.pairwise_cons.mp ho
    have h := ih ho
    intro j c hc hs
    have hji := List.mem_cons.mp (hs (List.mem_cons_self ..))
    have hj : i.1.1 ≤ j.1.1 := hji.elim (fun e => le_of_eq (by rw [e])) (hl j)
    obtain ⟨hn,hc'⟩ := List.pairwise_cons.mp hc
    have ht : c ⊆ xs := by
      intro k hk
      apply (List.mem_cons.mp (hs (List.mem_cons_of_mem _ hk))).resolve_left
      intro e
      exact (hj.trans_lt (hn k hk).1).ne (by rw [e])
    rcases hji with rfl | hj'
    · exact ⟨_,List.mem_cons_self ..,h.inner_ge (table_valid _) hc' ht hn⟩
    obtain ⟨d,hd,hd'⟩ := h j c hc (List.cons_subset.mpr ⟨hj',ht⟩)
    exact ⟨d,List.mem_cons_of_mem _ hd,hd'⟩

def paths (xs : Chain) := table (sorted xs).reverse

theorem paths_valid (xs : Chain) : Valid xs (paths xs) := by
  have hp : (sorted xs).reverse.Perm xs := (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  intro c hc
  obtain ⟨h,s⟩ := table_valid _ _ hc
  exact ⟨h,fun _ hi => hp.mem_iff.mp (s hi)⟩

theorem paths_complete (xs : Chain) : Complete xs (paths xs) := by
  have hp : (sorted xs).reverse.Perm xs := (List.reverse_perm _).trans (List.mergeSort_perm _ _)
  have hs : (sorted xs).reverse.Pairwise (fun i j => i.1.1 ≤ j.1.1) := by
    rw [List.pairwise_reverse]
    refine List.Pairwise.imp (R := fun i j => decide (j.1.1 ≤ i.1.1) = true)
      (fun {_ _} h => of_decide_eq_true h) (List.pairwise_mergeSort ?_ ?_ xs)
    · intro a b c h g
      exact decide_eq_true (le_trans (of_decide_eq_true g) (of_decide_eq_true h))
    · intro a b
      simp [le_total]
  intro i c h s
  exact table_complete hs i c h (fun _ hm => hp.mem_iff.mpr (s hm))

def longest (xs : Chain) := best (paths xs)

theorem longest_spec (xs : Chain) :
    (longest xs).Pairwise Nested ∧ longest xs ⊆ xs ∧
      ∀ c ⊆ xs, c.Pairwise Nested → c.length ≤ (longest xs).length := by
  have hm : (longest xs).Pairwise Nested ∧ longest xs ⊆ xs := by
    rcases (best_spec (paths xs)).1 with h | h
    · simp [longest,h]
    · exact paths_valid _ _ h
  refine ⟨hm.1,hm.2,?_⟩
  rintro (_|⟨j,c⟩) hs hc
  · exact Nat.zero_le _
  obtain ⟨d,hd,hle⟩ := paths_complete xs j c hc hs
  exact (Nat.succ_le_succ hle).trans ((best_spec _).2 _ hd)

def rank (xs : Chain) (i : Item) := (inner i (paths xs)).length

theorem rank_le (xs : Chain) (i : Item) : rank xs i ≤ (longest xs).length := by
  obtain ⟨hg,hs,_⟩ := (paths_valid xs).inner_spec i
  exact (longest_spec xs).2.2 _ hs hg

theorem rank_step (h : Nested i j) (hj : j ∈ xs) : rank xs j < rank xs i := by
  obtain ⟨hg,hs,hh⟩ := (paths_valid xs).inner_spec j
  exact (paths_complete xs).inner_ge (paths_valid xs)
    (List.pairwise_cons.mpr ⟨hh,hg⟩) (List.cons_subset.mpr ⟨hj,hs⟩)
    (by simpa using And.intro h (show ∀ k ∈ _, Nested i k from fun k hk => h.trans (hh _ hk)))

end DSA.Queue
