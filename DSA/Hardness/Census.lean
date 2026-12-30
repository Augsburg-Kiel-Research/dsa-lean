/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Snapshot

@[expose] public section

/-!
# Counting replacements and ranks

Each replaced role contributes a whole batch of m requests. Inside a
room the rank set of a role can change only when that role is replaced.
-/

namespace DSA.Hardness.Calendar
open Finset

variable {m : ℕ} (C : Calendar m)

/-- The total number of requests over all steps, including initialization. -/
theorem job_card : Fintype.card C.Job =
    (∑ n ∈ range (C.last+1), (univ.filter (fun a => C.replace n a = true)).card) * m := by
  unfold Job
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type,
    sum_range, sum_mul]
  apply Fintype.sum_congr
  intro n
  rw [Fintype.sum_prod_type, card_eq_sum_ones, sum_filter, sum_mul]
  apply Fintype.sum_congr
  intro a
  by_cases h : C.replace n.val a = true <;> simp [h]

noncomputable def ranks (f : Finset C.Job) (n : ℕ) (a : Fin 4) : Finset (Fin m) :=
  univ.filter (fun x => C.current n a x ∈ f)

noncomputable def count (f : Finset C.Job) (n : ℕ) (a : Fin 4) :=
  (C.ranks f n a).card

@[simp] theorem mem_ranks {f : Finset C.Job} {n : ℕ} {a : Fin 4} {x : Fin m} :
    x ∈ C.ranks f n a ↔ C.current n a x ∈ f := by
  simp [ranks]

theorem ranks_stay (f : Finset C.Job) (n : ℕ) (a : Fin 4)
    (hr : C.replace (n+1) a = false) :
    C.ranks f (n+1) a = C.ranks f n a := by
  ext x
  rw [mem_ranks, mem_ranks, C.current_stay n a x hr]

theorem count_stay (f : Finset C.Job) (n : ℕ) (a : Fin 4)
    (hr : C.replace (n+1) a = false) :
    C.count f (n+1) a = C.count f n a :=
  congrArg Finset.card (C.ranks_stay f n a hr)

end DSA.Hardness.Calendar
