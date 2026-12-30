/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxUnitRun

@[expose] public section

/-!
# Reuse of partially occupied auxiliary boxes

The name of a box is the first job originally assigned to it.
A ledger records one pair (job, box name) per residual job. An
interval coloring within each box recovers fixed rows at the end.
-/
namespace DSA.Box.Fine
open Finset

abbrev Ledger (ι : Type) := List (ι × ι)

variable {ι : Type} {X : Instance ι} {b L : ℕ} {a d : Ledger ι} {xs ys : List ι}

def jobs (a : Ledger ι) := a.map Prod.fst

def names (a : Ledger ι) := a.map Prod.snd

def live (X : Instance ι) (t : ℚ) (a : Ledger ι) :=
  names (a.filter fun r => active X t r.1)

theorem live_sub (X : Instance ι) (t : ℚ) (a : Ledger ι) :
    (live X t a).Sublist (names a) := List.filter_sublist.map _

@[simp] theorem jobs_add (a d : Ledger ι) : jobs (a++d) = jobs a ++ jobs d := List.map_append

@[simp] theorem names_add (a d : Ledger ι) : names (a++d) = names a ++ names d := List.map_append

@[simp] theorem live_nil (X : Instance ι) (t : ℚ) : live X t [] = [] := rfl

@[simp] theorem live_add (X : Instance ι) (t : ℚ) (a d : Ledger ι) :
    live X t (a++d) = live X t a ++ live X t d := by simp [live]

theorem live_length (X : Instance ι) (t : ℚ) (a : Ledger ι) :
    (live X t a).length = units (active X t) (jobs a) := by
  simp [live,jobs,names,units,List.filter_map,Function.comp_def]

theorem live_vanish {t : ℚ} (h : ∀ i ∈ jobs a, ¬X.Active i t) : live X t a = [] := by
  rw [← List.length_eq_zero_iff,live_length]
  exact Nat.eq_zero_of_not_pos fun hp =>
    let ⟨i,hi,ha⟩ := units_pos.mp hp
    h i hi (of_decide_eq_true ha)

theorem pair_job {i j : ι} (h : (i,j) ∈ a) : i ∈ jobs a :=
  List.mem_map.mpr ⟨(i,j),h,rfl⟩

theorem pair_name {i j : ι} (h : (i,j) ∈ a) : j ∈ names a :=
  List.mem_map.mpr ⟨(i,j),h,rfl⟩

theorem live_same {s t : ℚ} (h : ∀ i ∈ jobs a, X.Active i s ↔ X.Active i t) :
    live X s a = live X t a := by
  apply congrArg names
  apply List.filter_congr
  rintro ⟨i,j⟩ hij
  simp [active,h i (pair_job hij)]

theorem labels_zip (h : xs.length ≤ ys.length) : jobs (xs.zip ys) = xs :=
  List.map_fst_zip h

theorem names_zip (xs ys : List ι) : (names (xs.zip ys)).Sublist ys := by
  induction xs generalizing ys with
  | nil => simp [names]
  | cons i xs ih =>
    cases ys with
    | nil => simp [names]
    | cons j ys => exact (ih ys).cons_cons j

variable [DecidableEq ι]

def vacant (b : ℕ) (xs : List ι) :=
  xs.dedup.flatMap (fun i => List.replicate (b - xs.count i) i)

def Tight (b L : ℕ) (xs : List ι) : Prop :=
  (∀ i, xs.count i ≤ b) ∧ b * xs.toFinset.card ≤ xs.length + L

structure Valid (X : Instance ι) (b L : ℕ) (a : Ledger ι) : Prop where
  named : ∀ i ∈ names a, i ∈ jobs a
  load : ∀ t, Tight b L (live X t a)

theorem vacant_sub (b : ℕ) (xs : List ι) : vacant b xs ⊆ xs := by
  intro i hi
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi
  have he := (List.mem_replicate.mp h).2
  exact he.symm ▸ List.mem_dedup.mp hj

theorem vacant_count (b : ℕ) (xs : List ι) (i : ι) :
    (vacant b xs).count i ≤ b - xs.count i := by
  rw [vacant,List.count_flatMap,← List.sum_toFinset _ (List.nodup_dedup _)]
  simp [List.count_replicate,sum_ite_eq']
  split <;> omega

theorem total_count (xs : List ι) (S : Finset ι) (h : ∀ i ∈ xs, i ∈ S) :
    ∑ i ∈ S, xs.count i = xs.length := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    have hj := h j (List.mem_cons_self ..)
    rw [List.length_cons]
    simp only [List.count_cons,sum_add_distrib,beq_iff_eq,
      ih (fun i hi => h i (List.mem_cons_of_mem _ hi)),sum_ite_eq,ite_eq_left hj]

theorem vacant_length (h : Tight b L xs) :
    (vacant b xs).length + xs.length = b * xs.toFinset.card := by
  rw [vacant,List.length_flatMap,← List.sum_toFinset _ (List.nodup_dedup _)]
  simp only [List.toFinset_dedup,List.length_replicate]
  conv_lhs => rhs; rw [← total_count xs xs.toFinset (by simp)]
  rw [← sum_add_distrib]
  exact (sum_congr rfl (fun i _ => Nat.sub_add_cancel (h.1 i))).trans
    (by simp [mul_comm])

theorem valid_nil (X : Instance ι) (b L : ℕ) : Valid X b L [] := by
  constructor <;> simp [Tight,names]

end DSA.Box.Fine
