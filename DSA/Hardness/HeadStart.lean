/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Word
public import DSA.Hardness.HeadCells

@[expose] public section

/-!
# Reading the first alternating list from integral placements

For each iteration we use the cells of the fixed jobs, both departing
jobs and all eight new requests. The address word at each boundary is
the ordered list of labels, including the waiting requests.
-/

namespace DSA.Hardness.Head

open Finset Spacing
open Spacing.Division (Kind live size)
open Spacing.Division.Kind

/-- All addresses in an iteration. A fixed request keeps its label and
position. The seven requests replacing the merged parent have lifetimes
given by the five snapshots of the division table. -/
structure Round (K D a : ℕ) (J : Type) where
  fixed : Merge.Fixed J K D (7*a)
  label : ℕ → Job
  x : ℕ
  y : ℕ
  pos : Kind → ℕ
  head : fixed.Fits x (7*a)
  waiting : fixed.Fits y (2*(7*a))
  disjoint : Separate x (7*a) y (2*(7*a))
  fit : ∀ k, fixed.Fits (pos k) (size k * a)
  apart : ∀ j, ∀ k ∈ live j, ∀ k' ∈ live j, k ≠ k' →
    Separate (pos k) (size k * a) (pos k') (size k' * a)

variable {K D a n h : ℕ} {u v : Word}

namespace Round
variable {J : Type} (t : Round K D a J)

def retained := t.fixed.jobs.image t.fixed.pos

def before : Word :=
  word (Insert.insert t.x (Insert.insert t.y t.retained))
    (fun i => if i = t.x then .head else if i = t.y then .waiting else t.label i)

def after : Word :=
  word (Insert.insert (t.pos first)
    (Insert.insert (t.pos second) (Insert.insert (t.pos last) t.retained)))
    (fun i => if i = t.pos first then .red else if i = t.pos second then .head
      else if i = t.pos last then .blue else t.label i)

/-- The change in the address word follows from disjointness and the
small global surplus. No ordering of the head or waiting jobs is assumed. -/
theorem step (small : D < a) : Step t.before t.after := by
  obtain ⟨l,r,hfix,hx,hy,h₁,h₂,h₃,hnew⟩ :=
    Merge.head_cells t.fixed t.pos (by omega) small t.head t.waiting t.disjoint t.fit t.apart
  refine step_word t.retained t.label t.x t.y (t.pos first) (t.pos second) (t.pos last)
    (7*a) l r (by omega) ?_ hx hy h₁ h₂ h₃ t.disjoint hnew
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact hfix j hj

end Round

/-- The order observed after a division is the order before the next
merge. This condition permits the identities of waiting requests to be
forgotten. It does not impose an orientation on the division. -/
inductive Execution (K D a : ℕ) : ℕ → Word → Word → Prop
  | empty (u : Word) : Execution K D a 0 u u
  | next {n : ℕ} {v : Word} {J : Type} (t : Round K D a J) (tail : Execution K D a n t.after v) :
      Execution K D a (n+1) t.before v

theorem Execution.run (r : Execution K D a n u v) (small : D < a) : Run n u v := by
  induction r with
  | empty w => exact .nil w
  | next t _ ih => exact .cons (t.step small) ih

theorem Execution.order (r : Execution K D a h u v) (small : D < a)
    (hu : u.Perm (initial h)) :
    v.map finish = alternating h ∧ (v.map finish).count .red = h+1 ∧
    (v.map finish).count .blue = h ∧ (v.map finish).length = 2*h+1 :=
  ⟨alternating_of_run hu (r.run small), final_counts hu (r.run small)⟩

end DSA.Hardness.Head
