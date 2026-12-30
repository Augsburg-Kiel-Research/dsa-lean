/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAM

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

open DSA.Box DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest
open DSA.Machine.Boxing.Outer (Answer combine)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : Instance ι} {τ z : ℚ}
    {xs rs : List ι} {gs : List (List ι)} {tag : ι ↪ ℕ} {n N r : ℕ} {c : Call ι}

def amount (y : Answer) := y.1.length + y.2.flatten.length

theorem amount_combine (y z : Answer) : amount (combine y z) = amount y + amount z := by
  simp [amount,Boxing.Outer.combine];omega

omit [DecidableEq ι] [Fintype ι] in
theorem amount_answer (X : Instance ι) (tag : ι ↪ ℕ) (rs : List ι) (gs : List (List ι))
    (f : ι → ℕ) : amount (answer X tag rs gs f) = rs.length + gs.flatten.length := by
  rw [amount,answer]
  simp only [Tiny.entries,List.length_map,← List.map_flatten]

theorem split_length (u : Assumptions X τ) (h : xs.Nodup) (hn : ∀ i, tag i < n)
    (hm : ∀ i ∈ xs, X.Active i z) :
    let a := splitCohort X tag τ xs
    a.1.length + a.2.flatten.length = xs.length := by
  let D : Cohort.Data ι (Cohort.U n 1 1) :=
    ⟨X,tag,xs,n,1,1,1,loc 0 n,τ,one_pos,one_pos,u.pos,le_rfl,le_rfl,h,
      Cohort.cohort_length h (fun i _ => hn i),fun i _ => hn i,Cohort.cohort_sum h u.peak hm⟩
  have he := (Cohort.stream_perm D).length_eq
  rw [Cohort.stream,List.length_append] at he
  exact he

theorem fork_length (u : Assumptions X τ) (h : c.todo.Nodup) (hn : ∀ i, tag i < n) :
    let q := split X tag τ c
    amount q.partialOut + q.left.todo.length + q.right.todo.length = c.todo.length := by
  let m := pivot X c.lo c.hi τ c.past
  let ys := c.todo.filter (active X m)
  let zs := c.todo.filter fun i => !active X m i
  have hm : ∀ i ∈ ys, X.Active i m := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have he := split_length u (h.filter (active X m)) hn hm
  have hl := (List.filter_append_perm (active X m) c.todo).length_eq
  have hr := (List.filter_append_perm (firstSide X m) zs).length_eq
  rw [List.length_append] at hl hr
  let w := splitCohort X tag τ ys
  have hh : amount (split X tag τ c).partialOut = w.1.length + w.2.flatten.length :=
    amount_answer _ _ _ _ _
  change amount (split X tag τ c).partialOut + (zs.filter (firstSide X m)).length +
    (zs.filter (fun i => !firstSide X m i)).length = _
  rw [hh,add_assoc,hr]
  exact (congrArg (· + zs.length) he).trans hl

theorem count_le (u : Assumptions X τ) (h : c.todo.Nodup) (hn : ∀ i, tag i < n) :
    amount (run X tag τ r c).out ≤ c.todo.length := by
  induction r generalizing c with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [run]
    split
    · exact Nat.zero_le _
    let q := split X tag τ c
    have hl := ih (c := q.left) ((h.filter _).filter _)
    have hr := ih (c := q.right) ((h.filter _).filter _)
    have he : amount q.partialOut + q.left.todo.length + q.right.todo.length = c.todo.length :=
      fork_length u h hn
    simp only [Fork.finish,amount_combine]
    rw [← he,add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add hl hr) _

omit [Fintype ι] in
theorem family_mem {J S : Finset ι} (h : Family X τ J S (labels gs)) :
    gs.flatten.toFinset = J \ S := by
  rw [← h.partition]
  ext i
  simp [labels,List.mem_flatten]

theorem distinct (u : Assumptions X τ) (hn : ∀ i, tag i < n) (h : xs.Nodup)
    (f : ι → ℕ) (he : (compute X tag τ xs N).out = answer X tag rs gs f)
    (hf : Family X τ univ rs.toFinset (labels gs)) :
    gs.flatten.Nodup := by
  have hl : amount (compute X tag τ xs N).out ≤ xs.length :=
    count_le (c := root xs N) u h hn
  rw [he,amount_answer] at hl
  have hc : gs.flatten.toFinset.card = gs.flatten.length := by
    refine le_antisymm (List.toFinset_card_le _) ?_
    have he := (family_mem hf)
    have hh := xs.toFinset.card_le_univ
    rw [List.toFinset_card_of_nodup h] at hh
    rw [he,card_sdiff_of_subset hf.subset,card_univ]
    have := rs.toFinset_card_le
    omega
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := Multiset.ofList gs.flatten)).mp hc

end DSA.RAM.Grouping.Catalogue
