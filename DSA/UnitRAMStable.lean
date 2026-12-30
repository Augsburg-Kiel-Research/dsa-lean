/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMRecover

@[expose] public section

/-!
# Stable endpoint orders

After the first two stable sorts the two lists can be maintained
by deletion. The following lemmas account for ties in either order,
including ties in both endpoints. Labels identify occurrences.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

section
variable {i j : ι}

def earlier (xs : List ι) (i j : ι) := [i,j].Sublist xs

theorem earlier.left (h : earlier xs i j) : i ∈ xs := h.subset (by simp)
theorem earlier.right (h : earlier xs i j) : j ∈ xs := h.subset (by simp)

theorem earlier.cons_iff {k : ι} : earlier (k::xs) i j ↔ earlier xs i j ∨ i = k ∧ j ∈ xs := by
  constructor
  · intro h
    unfold earlier at h
    cases h with
    | cons _ h => exact Or.inl h
    | cons_cons _ h => exact Or.inr ⟨rfl,List.singleton_sublist.mp h⟩
  · rintro (h|⟨rfl,h⟩)
    · exact List.Sublist.cons _ h
    · exact List.Sublist.cons_cons _ (List.singleton_sublist.mpr h)

theorem earlier.total (hi : i ∈ xs) (hj : j ∈ xs) (hne : i ≠ j) :
    earlier xs i j ∨ earlier xs j i := by
  induction xs with
  | nil => simp at hi
  | cons k xs ih =>
    rw [cons_iff,cons_iff]
    rcases List.mem_cons.mp hi with rfl|hi'
    · exact Or.inl (Or.inr ⟨rfl,(List.mem_cons.mp hj).resolve_left hne.symm⟩)
    rcases List.mem_cons.mp hj with rfl|hj'
    · exact Or.inr (Or.inr ⟨rfl,hi'⟩)
    exact (ih hi' hj').imp Or.inl Or.inl

theorem earlier.asymm (hd : xs.Nodup) (h : earlier xs i j) (h' : earlier xs j i) : False := by
  induction xs with
  | nil => exact List.not_mem_nil h.left
  | cons k xs ih =>
    rcases cons_iff.mp h with h|⟨rfl,h⟩ <;> rcases cons_iff.mp h' with h'|⟨e,h'⟩
    · exact ih (List.nodup_cons.mp hd).2 h h'
    · exact hd.notMem (e ▸ h.right)
    · exact hd.notMem h'.right
    · exact hd.notMem h'

theorem earlier.ne (hd : xs.Nodup) (h : earlier xs i j) : i ≠ j :=
  fun e => earlier.asymm hd h (e ▸ h)

theorem earlier.filter {p : ι → Bool} (h : earlier xs i j) (hi : p i = true)
    (hj : p j = true) : earlier (xs.filter p) i j := by
  simpa [earlier,hi,hj] using List.Sublist.filter p h

theorem order_eq (hp : xs.Perm ys) (hd : ys.Nodup)
    (h : ∀ {i j}, earlier xs i j → earlier ys i j) : xs = ys := by
  apply hp.eq_of_pairwise (le:=earlier ys) _ (List.pairwise_of_forall_sublist h)
    (List.pairwise_of_forall_sublist (fun h => h))
  exact fun _ _ _ _ h₁ h₂ => False.elim (earlier.asymm hd h₁ h₂)

structure Stable (ι : Type) where
  rel : ι → ι → Bool
  trans : ∀ i j k, rel i j = true → rel j k = true → rel i k = true
  total : ∀ i j, (rel i j || rel j i) = true

namespace Stable

def order (A : Stable ι) : Box.Order ι :=
  ⟨fun xs => xs.mergeSort A.rel,fun xs => List.mergeSort_perm xs _⟩

def Sorted (A : Stable ι) (xs : List ι) := xs.Pairwise (fun i j => A.rel i j = true)

theorem sorted (A : Stable ι) (xs : List ι) : A.Sorted (A.order.sort xs) :=
  List.pairwise_mergeSort A.trans A.total xs

theorem keep (A : Stable ι) (h : earlier xs i j) (hij : A.rel i j = true) :
    earlier (A.order.sort xs) i j :=
  List.pair_sublist_mergeSort A.trans A.total hij h

variable {A B : Stable ι}

theorem Sorted.force (ho : A.Sorted xs) (hi : i ∈ xs) (hj : j ∈ xs)
    (hne : i ≠ j) (h : ¬ A.rel j i = true) : earlier xs i j :=
  (earlier.total hi hj hne).resolve_right (fun h' => h (List.Pairwise.forall_sublist ho h'))

theorem reverse (A : Stable ι) (hd : xs.Nodup) (h : earlier (A.order.sort xs) i j)
    (h' : A.rel j i = true) : earlier xs i j := by
  have hp := A.order.perm xs
  have hd' := hp.nodup_iff.mpr hd
  exact (earlier.total (hp.mem_iff.mp h.left) (hp.mem_iff.mp h.right) (h.ne hd')).resolve_right
    (fun hji => earlier.asymm hd' h (A.keep hji h'))

theorem reorder (A : Stable ι) (h : B.Sorted xs) (hd : xs.Nodup) :
    A.order.sort (B.order.sort (A.order.sort xs)) = A.order.sort xs := by
  let ys := A.order.sort xs
  let zs := B.order.sort ys
  have hp : (A.order.sort zs).Perm ys := (A.order.perm zs).trans (B.order.perm ys)
  have hy : ys.Nodup := (A.order.perm xs).nodup_iff.mpr hd
  symm
  apply order_eq hp.symm (hp.nodup_iff.mpr hy)
  intro i j hij
  by_cases hb : B.rel i j = true
  · exact A.keep (B.keep hij hb) ((A.sorted xs).forall_sublist hij)
  · apply (A.sorted zs).force (hp.mem_iff.mpr hij.left) (hp.mem_iff.mpr hij.right) (hij.ne hy)
    intro ha
    have hh := A.reverse hd hij ha
    exact hb (List.Pairwise.forall_sublist h hh)

theorem filter (A : Stable ι) (hd : xs.Nodup) (p : ι → Bool) :
    A.order.sort (xs.filter p) = (A.order.sort xs).filter p := by
  have hp := A.order.perm xs
  have hq := (A.order.perm (xs.filter p)).trans (hp.filter p).symm
  have hu := hp.nodup_iff.mpr hd
  have hv := hu.filter p
  apply order_eq hq hv
  intro i j hij
  have hi := hq.mem_iff.mp hij.left
  have hj := hq.mem_iff.mp hij.right
  by_cases h : A.rel j i = true
  · have hs := A.reverse (hd.filter p) hij h
    have he := A.keep (List.Sublist.trans hs List.filter_sublist)
      (List.Pairwise.forall_sublist (A.sorted _) hij)
    exact he.filter (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2
  · exact (Sorted.force (A:=A) (List.Pairwise.filter p (A.sorted _)) hi hj
      (hij.ne (hq.nodup_iff.mpr hv)) h)

end Stable
end

end DSA.Box.Fast
