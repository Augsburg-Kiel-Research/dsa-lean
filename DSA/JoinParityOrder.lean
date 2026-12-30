/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPile

@[expose] public section

/-!
# Choosing the order at the central slot

Sort the odd central requests by decreasing start and by increasing
end. The active bits on the corresponding side then form a suffix.
Prepend an always absent dummy exactly when the cardinality is odd.
Apply the two matching lemma to these orders.
-/

namespace DSA.Join.Matchings
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {t : ℚ} {d : ι → ℕ}

def dim (d : ι → ℕ) : Option ι → ℕ
  | none => 1
  | some i => d i

def testAt (X : Instance ι) (x : ℚ) : Option ι → Bool
  | none => false
  | some i => decide (X.Active i x)

structure Order (X : Instance ι) (t : ℚ) (d : ι → ℕ) where
  evens : List (Option ι)
  odds : Pairs (Option ι)
  dummy : ℕ
  small : dummy ≤ 1
  even : ∀ i ∈ evens, dim d i % 2 = 0
  odd : ∀ i ∈ vertices odds, dim d i % 2 = 1
  perm : (evens ++ vertices odds).Perm
    ((X.live t).toList.map some ++ List.replicate dummy none)
  left : ∀ x ≤ t, inner (testAt X x) odds ≤ 1
  right : ∀ x, t ≤ x → outer (testAt X x) odds false ≤ 3

def sorted (f : ι → ℚ) (xs : List ι) := xs.mergeSort fun i j => decide (f i ≤ f j)

omit [Fintype ι] in
theorem sorted_perm (f : ι → ℚ) (xs : List ι) : (sorted f xs).Perm xs :=
  List.mergeSort_perm _ _

omit [Fintype ι] in
theorem sorted_property (f : ι → ℚ) (xs : List ι) :
    (sorted f xs).Pairwise fun i j => f i ≤ f j := by
  refine List.Pairwise.imp (R := fun i j => decide (f i ≤ f j) = true)
    (fun {_ _} he => of_decide_eq_true he) (List.pairwise_mergeSort ?_ ?_ xs)
  · intro i j k h g
    exact decide_eq_true (le_trans (of_decide_eq_true h) (of_decide_eq_true g))
  · intro i j
    simp [le_total (f i) (f j)]

def ordered (f : ι → ℚ) (xs : List ι) :=
  List.replicate (xs.length % 2) none ++ (sorted f xs).map some

omit [Fintype ι] in
theorem ordered_perm (f : ι → ℚ) (xs : List ι) :
    (ordered f xs).Perm (xs.map some ++ List.replicate (xs.length % 2) none) :=
  (List.Perm.append_left _ ((sorted_perm _ _).map _)).trans List.perm_append_comm

theorem ordered_ascending {xs : List ι} (hs : ∀ i ∈ xs, i ∈ X.live t)
    {x : ℚ} {f : ι → ℚ}
    (ho : ∀ i ∈ X.live t, ∀ j ∈ X.live t, f i ≤ f j → X.Active i x → X.Active j x) :
    Ascending (testAt X x) (ordered f xs) := by
  have aux (ys : List ι) (hh : ∀ i ∈ ys, i ∈ X.live t)
      (hp : ys.Pairwise fun i j => f i ≤ f j) :
      Ascending (testAt X x) (ys.map some) := by
    induction ys with
    | nil => exact List.Pairwise.nil
    | cons i ys ih =>
      obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hp
      refine List.pairwise_cons.mpr ⟨?_,ih (fun j hj => hh _ (List.mem_cons_of_mem _ hj)) hr⟩
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      simpa [testAt] using ho i (hh _ (List.mem_cons_self ..))
        j (hh _ (List.mem_cons_of_mem _ hj)) (hl j hj)
  have he := aux (sorted f xs) (fun i hi => hs i ((sorted_perm _ _).mem_iff.mp hi))
    (sorted_property _ _)
  unfold ordered
  rcases (show xs.length%2 = 0 ∨ xs.length%2 = 1 by omega) with hh|hh
  · simpa [hh] using he
  · rw [hh]
    exact List.pairwise_cons.mpr ⟨by simp [testAt],he⟩

theorem order_exists (X : Instance ι) (t : ℚ) (d : ι → ℕ) : Nonempty (Order X t d) := by
  let xs := (X.live t).toList
  let p := fun i => decide (d i % 2 = 0)
  let A := xs.filter p
  let B := xs.filter (fun i => !(p i))
  have hs : ∀ i ∈ B, i ∈ X.live t := fun i hi => mem_toList.mp (List.mem_filter.mp hi).1
  let f := fun i => -X.start i
  have hp := ordered_perm f B
  have hq := ordered_perm X.stop B
  have he : (ordered f B).length % 2 = 0 := by
    rw [hp.length_eq,List.length_append,List.length_map,List.length_replicate]
    omega
  obtain ⟨P,hP,hl,hr⟩ := two_orders (hp.trans hq.symm) he
  have hh := hP.trans hp
  refine ⟨⟨A.map some,P,B.length%2,by omega,?_,?_,?_,?_,?_⟩⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro a ha
    rcases List.mem_append.mp (hh.mem_iff.mp ha) with ha|ha
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      have hh := (List.mem_filter.mp hi).2
      simp only [p,Bool.not_eq_true',decide_eq_false_iff_not] at hh
      change d i % 2 = 1
      omega
    · have h := (List.mem_replicate.mp ha).2
      subst a
      rfl
  · apply (List.Perm.append_left _ hh).trans
    rw [← List.append_assoc,← List.map_append]
    exact List.Perm.append_right _ ((List.filter_append_perm p xs).map _)
  · intro x hx
    apply hl _ (ordered_ascending hs ?_)
    intro i _ j hj he ha
    exact ⟨(neg_le_neg_iff.mp he).trans ha.1,hx.trans_lt (X.mem_live.mp hj).2⟩
  · intro x hx
    apply hr _ (ordered_ascending hs ?_)
    intro i _ j hj he ha
    exact ⟨(X.mem_live.mp hj).1.trans hx,ha.2.trans_le he⟩

end DSA.Join.Matchings
