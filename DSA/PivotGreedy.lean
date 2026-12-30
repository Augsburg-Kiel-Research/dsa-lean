/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PivotTest

@[expose] public section

namespace DSA.Project.Pivot

open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}

/-! Process distinct starts from right to left. At x test the requests
entirely between x and the nearest pivot on its right. A failed test
forces a new pivot in that very gap in *every* feasible solution. -/

variable {A : Finset ι} {b : ℚ} {M T : Finset ℚ} {x : ℚ}

def gap (X : Instance ι) (A : Finset ι) (M : Finset ℚ) (x : ℚ) :=
  A.filter fun i => x ≤ X.start i ∧ ∀ u ∈ M, X.stop i ≤ u

def small (X : Instance ι) (A : Finset ι) (b : ℚ) :=
  ∀ t, ∑ i ∈ X.live t ∩ A, X.height i ≤ b

def charged (T M : Finset ℚ) := T.filter fun t => ∃ u ∈ M, u ≤ t

theorem small_mono {B : Finset ι} (h : small X A b) (hs : B ⊆ A) : small X B b :=
  fun t => (sum_le_sum_of_subset_of_nonneg (inter_subset_inter_left hs)
    (fun i _ _ => (X.pos i).le)).trans (h t)

theorem charge (ht : adequate X A T b) (hn : ¬small X (gap X A M x) b) :
    (charged T M).card < (charged T (insert x M)).card := by
  refine card_lt_card ⟨?_,fun h => hn ?_⟩
  · intro t h
    obtain ⟨ht,u,hu,hl⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ht,u,mem_insert_of_mem hu,hl⟩
  · refine small_mono (show small X (missed X A T) b from ht) ?_
    intro i hi
    obtain ⟨hi,hx,he⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    rintro ⟨t,htt,ha⟩
    obtain ⟨_,u,hu,hl⟩ := mem_filter.mp (h
      (mem_filter.mpr ⟨htt,x,mem_insert_self _ _,hx.trans ha.1⟩))
    exact ha.2.not_ge ((he u hu).trans hl)

def seen (X : Instance ι) (A : Finset ι) (l : List ℚ) :=
  A.filter fun i => X.start i ∈ l

variable {l : List ℚ}

theorem extend_skip (h : adequate X (seen X A l) M b)
    (hl : ∀ u ∈ l, x ≤ u) (hm : ∀ u ∈ M, x ≤ u)
    (hs : small X (gap X A M x) b) : adequate X (seen X A (x :: l)) M b := by
  intro t
  by_cases hn : ∃ i ∈ X.live t ∩ missed X (seen X A (x::l)) M, X.start i = x
  · obtain ⟨i,hi,he⟩ := hn
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    have hu (u : ℚ) (hu : u ∈ M) : t < u := by
      by_contra! h'
      exact (mem_filter.mp h₂).2 ⟨u,hu,he ▸ hm u hu,h'.trans_lt (X.mem_live.mp h₁).2⟩
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (X.pos i).le)).trans (hs t)
    intro j hj
    obtain ⟨ha,hj⟩ := mem_inter.mp hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hj,hst⟩ := mem_filter.mp hj
    refine mem_inter.mpr ⟨ha,mem_filter.mpr ⟨hj,?_,?_⟩⟩
    · exact (List.mem_cons.mp hst).elim (fun h => h.ge) (hl _)
    · exact fun u h => le_of_not_gt fun h' => hj' ⟨u,h,
        (X.mem_live.mp ha).1.trans (hu u h).le,h'⟩
  · refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (X.pos i).le)).trans (h t)
    intro i hi
    obtain ⟨ha,hb⟩ := mem_inter.mp hi
    obtain ⟨hb,hc⟩ := mem_filter.mp hb
    obtain ⟨hb,hd⟩ := mem_filter.mp hb
    exact mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,
      (List.mem_cons.mp hd).resolve_left (fun he => hn ⟨i,hi,he⟩)⟩,hc⟩⟩

theorem extend_mark (h : adequate X (seen X A l) M b) :
    adequate X (seen X A (x::l)) (insert x M) b := by
  refine small_mono (show small X (missed X (seen X A l) M) b from h) ?_
  intro i hi
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,(List.mem_cons.mp hs).resolve_left ?_⟩,?_⟩
  · exact fun he => hn ⟨x,mem_insert_self _ _,he ▸ X.active_start i⟩
  · rintro ⟨u,hu,h⟩
    exact hn ⟨u,mem_insert_of_mem hu,h⟩

end
end DSA.Project.Pivot
