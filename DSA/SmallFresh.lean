/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallLedger

@[expose] public section

/-!
# Charging newly opened auxiliary boxes

The names of fresh boxes come from their own members. Splitting at
empty times later makes it sufficient to count active names only.
-/
namespace DSA.Box.Fine
open Finset

variable {ι : Type}

def named (l : List ι) := l.map fun i => (i,l.headD i)
def opened (gs : List (List ι)) : Ledger ι := gs.flatMap named

@[simp] theorem jobs_named (l : List ι) : jobs (named l) = l := by simp [jobs,named,Function.comp_def]

@[simp] theorem jobs_opened (gs : List (List ι)) : jobs (opened gs) = gs.flatten := by
  induction gs with
  | nil => rfl
  | cons l gs ih =>
    rw [List.flatten_cons,show opened (l::gs) = named l ++ opened gs from List.flatMap_cons]
    simp [ih]

theorem member_named (l : List ι) (i : ι) (h : i ∈ names (named l)) : i ∈ l := by
  cases l with
  | nil => simp [names,named] at h
  | cons j l =>
    obtain ⟨k,_,he⟩ := List.mem_map.mp (show i ∈ (j::l).map (fun _ => j) by
      simpa [names,named,List.map_map,Function.comp_def] using h)
    subst i
    exact List.mem_cons_self ..

theorem member_opened (gs : List (List ι)) (i : ι) (h : i ∈ names (opened gs)) :
    i ∈ gs.flatten := by
  rw [names,opened,List.map_flatMap] at h
  obtain ⟨l,hl,hi⟩ := List.mem_flatMap.mp h
  exact List.mem_flatten.mpr ⟨l,hl,member_named _ _ hi⟩

variable [DecidableEq ι] {X : Instance ι} {b : ℕ} {gs : List (List ι)}

theorem active_name (X : Instance ι) (l : List ι) (t : ℚ) :
    (live X t (named l)).toFinset.card ≤ if l.any (active X t) then 1 else 0 := by
  split
  · apply card_le_one.mpr
    intro i hi j hj
    have hu := (live_sub X t (named l)).subset (List.mem_toFinset.mp hi)
    have hv := (live_sub X t (named l)).subset (List.mem_toFinset.mp hj)
    cases l with
    | nil => simp [names,named] at hu
    | cons k l =>
      have he (i : ι) (h : i ∈ names (named (k::l))) : i = k := by
        simp [names,named,List.map_map,Function.comp_def] at h
        tauto
      exact (he i hu).trans (he j hv).symm
  · rename_i h
    have hv : live X t (named l) = [] := by
      apply live_vanish
      rw [jobs_named]
      exact fun i hi ha => h (List.any_eq_true.mpr ⟨i,hi,decide_eq_true ha⟩)
    simp [hv]

theorem fresh_price (X : Instance ι) (gs : List (List ι)) (t : ℚ) :
    (live X t (opened gs)).toFinset.card ≤ units (fun g => g.any (active X t)) gs := by
  induction gs with
  | nil => simp [opened]
  | cons l gs ih =>
    rw [show opened (l::gs) = named l ++ opened gs from List.flatMap_cons,live_add,
      List.toFinset_append]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add (active_name X l t) ih).trans
    simp only [units,List.filter_cons]
    split <;> simp [Nat.add_comm]

theorem fresh_capacity (h : Sized b gs) (hn : gs.flatten.Nodup) (i : ι) :
    (names (opened gs)).count i ≤ if i ∈ gs.flatten then b else 0 := by
  by_cases he : i ∈ gs.flatten
  · rw [ite_eq_left he]
    induction gs with
    | nil => simp [opened,names]
    | cons l gs ih =>
      rw [List.flatten_cons] at hn he
      obtain ⟨_,hn',hd⟩ := List.nodup_append.mp hn
      rw [show opened (l::gs) = named l ++ opened gs from List.flatMap_cons,names_add,
        List.count_append]
      rcases List.mem_append.mp he with hi | hi
      · rw [List.count_eq_zero.mpr (fun hm => hd i hi i (member_opened _ _ hm) rfl),add_zero]
        exact List.count_le_length.trans (by simpa [names,named] using (h l (List.mem_cons_self ..)).2)
      · rw [List.count_eq_zero.mpr (fun hm => hd i (member_named _ _ hm) i hi rfl),zero_add]
        exact ih (fun x hx => h _ (List.mem_cons_of_mem _ hx)) hn' hi
  · rw [ite_eq_right he,List.count_eq_zero.mpr (fun hm => he (member_opened _ _ hm))]

end DSA.Box.Fine
