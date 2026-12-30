/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupNode

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

variable [DecidableEq ι] {xs : List ι} {tag : ι ↪ ℕ} {key : ι → ℚ}

def ranks (X : Instance ι) : List ι → ℚ → (ι → ℚ) → (ι → ℚ)
  | [], _, r => r
  | i::xs, t, r => ranks X xs (t+X.height i) (Function.update r i t)

def ordered (tag : ι ↪ ℕ) (key : ι → ℚ) (xs : List ι) :=
  xs.mergeSort fun i j => !Tiny.before tag key j i

def cumulative (X : Instance ι) (tag : ι ↪ ℕ) (key : ι → ℚ) (xs : List ι) :=
  ranks X (ordered tag key xs) 0 (fun _ => 0)

theorem ranks_skip (X : Instance ι) (t : ℚ) (r : ι → ℚ) {i : ι} (hi : i ∉ xs) :
    ranks X xs t r i = r i := by
  induction xs generalizing t r with
  | nil => rfl
  | cons j xs ih =>
    simp only [List.mem_cons,not_or] at hi
    rw [ranks,ih _ _ hi.2,Function.update_of_ne hi.1]

theorem rank_scan (X : Instance ι) (t : ℚ) (r : ι → ℚ)
    (hn : xs.Nodup) (hs : xs.Pairwise (fun i j => Tiny.before tag key i j = true)) :
    ∀ i ∈ xs, ranks X xs t r i = t + rank X tag xs.toFinset key i := by
  induction xs generalizing t r with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi,hx⟩ := List.nodup_cons.mp hn
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp hs
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rw [ranks,ranks_skip _ _ _ hi,rank,List.toFinset_cons]
      have he : (insert j xs.toFinset).filter (fun l => Tiny.before tag key l j) = ∅ := by
        ext u
        simp only [mem_filter,mem_insert,List.mem_toFinset,notMem_empty,iff_false]
        rintro ⟨rfl|hu,h⟩
        · simp [Tiny.before] at h
        · have hb := before_trans h (hl _ hu)
          simp [Tiny.before] at hb
      simp [he]
    · have hlt := hl j hj
      rw [ranks,ih _ _ hx hr _ hj,rank,rank,List.toFinset_cons,filter_insert,
        ite_eq_left hlt,sum_insert (fun h => hi (List.mem_toFinset.mp (mem_filter.mp h).1))]
      ring

theorem cumulative_eq (X : Instance ι) (tag : ι ↪ ℕ) (key : ι → ℚ)
    (hn : xs.Nodup) {i : ι} (hi : i ∈ xs) :
    cumulative X tag key xs i = rank X tag xs.toFinset key i := by
  let le := fun i j => !Tiny.before tag key j i
  have hp : (ordered tag key xs).Perm xs := List.mergeSort_perm _ _
  have hx := hp.nodup_iff.mpr hn
  have hr {u v : ι} : le u v = true ↔ u = v ∨ Tiny.before tag key u v := by
    by_cases h : u = v
    · simp [le,h,Tiny.before]
    rcases before_total tag key h with h'|h'
    · have he : Tiny.before tag key v u = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        have := before_trans h' hh
        simp [Tiny.before] at this
      simp [le,h',he]
    · have he : Tiny.before tag key u v = false := by
        apply Bool.eq_false_iff.mpr
        intro hh
        have := before_trans h' hh
        simp [Tiny.before] at this
      simp [le,h',he,h]
  have hs : (ordered tag key xs).Pairwise (fun i j => le i j = true) := by
    apply List.pairwise_mergeSort
    · intro i j k hij hjk
      rw [hr] at hij hjk ⊢
      rcases hij with rfl|hij
      · exact hjk
      rcases hjk with rfl|hjk
      · exact Or.inr hij
      exact Or.inr (before_trans hij hjk)
    · intro i j
      by_cases h : i = j
      · simp [(hr.mpr (Or.inl h))]
      rcases before_total tag key h with h'|h'
      · simp [hr.mpr (Or.inr h')]
      · simp [hr.mpr (Or.inr h')]
  have h₁ : (ordered tag key xs).Pairwise (fun i j => Tiny.before tag key i j = true) :=
    (hs.and hx).imp fun h => (hr.mp h.1).resolve_left h.2
  have heq : (ordered tag key xs).toFinset = xs.toFinset := by ext;simp [hp.mem_iff]
  rw [cumulative,rank_scan _ _ _ hx h₁ _ (hp.mem_iff.mpr hi),zero_add,heq]

end DSA.RAM.Grouping
