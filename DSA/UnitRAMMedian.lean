/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxUnitRun

@[expose] public section

/-!
# Median marks in the unit boxing recursion

Sort once by start. Every child inherits the order, and all its
requests lie strictly on one side of the progress mark. Ties at
the median go into cohorts at this node.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

def Arrivals (X : Instance ι) (xs : List ι) :=
  xs.Pairwise fun i j => X.start i ≤ X.start j

theorem arrivals (X : Instance ι) (xs : List ι) : Arrivals X ((byStart X).sort xs) := by
  apply List.Pairwise.imp _ (List.pairwise_mergeSort
    (le := fun i j => decide (X.start i ≤ X.start j)) _ _ xs)
  · intro _ _ h
    exact of_decide_eq_true h
  · intro _ _ _ hij hjk
    exact decide_eq_true (le_trans (of_decide_eq_true hij) (of_decide_eq_true hjk))
  · intro i j
    simp [le_total]

def median (X : Instance ι) (xs : List ι) : ℚ :=
  if h : xs.length/2 < xs.length then X.start xs[xs.length/2] else 0

theorem median_split (h : 0 < xs.length) (ho : Arrivals X xs) :
    ∃ (l r : List ι) (a : ι), xs = l ++ a :: r ∧ l.length ≤ xs.length/2 ∧
      r.length ≤ xs.length/2 ∧ X.start a = median X xs ∧
      (∀ i ∈ l, X.start i ≤ median X xs) ∧ (∀ i ∈ r, median X xs ≤ X.start i) := by
  let k := xs.length/2
  have hk : k < xs.length := by unfold k;omega
  let l := xs.take k
  let r := xs.drop (k+1)
  have he : l ++ xs[k] :: r = xs := by
    have hh := List.take_append_drop (k+1) xs
    rw [List.take_succ_eq_append_getElem hk,List.append_assoc,List.singleton_append] at hh
    exact hh
  have hs : Arrivals X (l ++ xs[k] :: r) := he.symm ▸ ho
  have ha : X.start xs[k] = median X xs := by rw [median,dite_eq_left hk]
  refine ⟨l,r,xs[k],he.symm,?_,?_,ha,?_,?_⟩
  · simp [l,k]
  · simp only [r,List.length_drop,k];omega
  · rw [← ha]
    exact fun i hi => (List.pairwise_append.mp hs).2.2 i hi _ List.mem_cons_self
  · rw [← ha]
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1

theorem one_side {k : List ℚ} (hm : u ∈ ms) (hkey : ∀ i ∈ ys, key ms (X.start i) = k)
    (hno : ∀ i ∈ ys, ¬ X.Active i u) :
    (∀ i ∈ ys, X.start i < u) ∨ (∀ i ∈ ys, u < X.start i) := by
  by_cases hk : u ∈ k
  · right
    intro i hi
    have h : u ≤ X.start i := of_decide_eq_true (List.mem_filter.mp (show u ∈ key ms (X.start i)
      by rw [hkey i hi];exact hk)).2
    exact h.lt_of_ne (by rintro rfl;exact hno i hi (X.active_start i))
  · left
    intro i hi
    apply lt_of_not_ge
    intro h
    apply hk
    rw [← hkey i hi]
    exact List.mem_filter.mpr ⟨hm,decide_eq_true h⟩

theorem median_half (ho : Arrivals X xs) (hy : ys.Sublist xs)
    (hs : (∀ i ∈ ys, X.start i < median X xs) ∨ (∀ i ∈ ys, median X xs < X.start i)) :
    ys.length ≤ xs.length/2 := by
  by_cases hz : 0 < xs.length
  · obtain ⟨l,r,a,he,hl,hr,ha,h₁,h₂⟩ := median_split hz ho
    rcases hs with hs|hs
    · let p := fun i => decide (X.start i < median X xs)
      have hh := (hy.filter p).length_le
      rw [List.filter_eq_self.mpr (fun i hi => decide_eq_true (hs i hi))] at hh
      have h' : xs.filter p = l.filter p := by
        have h'' : (a::r).filter p = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro i hi hp
          have hlt : X.start i < median X xs := of_decide_eq_true hp
          rcases List.mem_cons.mp hi with rfl|hi
          · exact hlt.not_ge ha.ge
          · exact hlt.not_ge (h₂ i hi)
        rw [he,List.filter_append,h'',List.append_nil]
      rw [h'] at hh
      exact hh.trans ((List.length_filter_le _ _).trans hl)
    · let p := fun i => decide (median X xs < X.start i)
      have hh := (hy.filter p).length_le
      rw [List.filter_eq_self.mpr (fun i hi => decide_eq_true (hs i hi))] at hh
      have h' : xs.filter p = r.filter p := by
        have h'' : l.filter p = [] := List.filter_eq_nil_iff.mpr fun i hi hp =>
          (h₁ i hi).not_gt (of_decide_eq_true hp)
        rw [he,List.filter_append,h'',List.nil_append,List.filter_cons]
        have hn : p a = false := decide_eq_false ha.le.not_gt
        rw [hn];rfl
      rw [h'] at hh
      exact hh.trans ((List.length_filter_le _ _).trans hr)
  · have := hy.length_le
    omega

theorem child_half {k : List ℚ} (ho : Arrivals X xs) (hm : median X xs ∈ ms)
    (hy : ys.Sublist (xs.filter fun i => !(hits X ms i)))
    (hkey : ∀ i ∈ ys, key ms (X.start i) = k) : ys.length ≤ xs.length/2 := by
  apply median_half ho (hy.trans List.filter_sublist)
  apply one_side hm hkey
  intro i hi ha
  have hp := (List.mem_filter.mp (hy.subset hi)).2
  have hh : hits X ms i = true := hits_iff.mpr ⟨_,hm,ha⟩
  simp [hh] at hp

end DSA.Box.Fast
