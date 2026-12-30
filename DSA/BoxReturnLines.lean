/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReturnPayload

@[expose] public section

namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Exact.VectorSort (indices)
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s W K : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs is : List ℕ} {e : E} {S : ℕ → Prop} {X : Instance ℕ} {l r f : ℕ → ℕ}


open Recover (lines tasks jobs)

theorem filter_rem (f : ℕ → ℕ) (b : ℕ) (xs : List ℕ) (h : i < j) :
    (xs.filter fun x => !(chosen f b j x)).filter (chosen f b i) =
      xs.filter (chosen f b i) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases hx : f x / b = i
  · simp [chosen,hx,h.ne]
  · simp [chosen,hx]

theorem same_lines (he : ∀ i < j, xs.filter (chosen f b i) = ys.filter (chosen f b i)) :
    lines b f j xs = lines b f j ys := by
  induction j generalizing xs ys with
  | zero => rfl
  | succ j ih =>
    rw [lines,lines]
    refine congrArg₂ List.cons (he j (by omega)) (ih ?_)
    intro i hi
    exact (filter_rem f b xs hi).trans ((he _ (by omega)).trans (filter_rem f b ys hi).symm)

theorem next_line (f : ℕ → ℕ) (b j : ℕ) (xs : List ℕ) :
    lines b f (j+1) xs = xs.filter (chosen f b j) :: lines b f j xs := by
  rw [lines]
  exact congrArg (List.cons _) (same_lines (fun _ hi => filter_rem f b xs hi))

def pending (X : Instance ℕ) (l r f : ℕ → ℕ) (b j : ℕ) (xs : List ℕ) :=
  Recover.payload l r f (jobs X b f j xs)

theorem next_band (h : Input B W n X l r m) (hl : Labels n xs) (f : ℕ → ℕ) (b j : ℕ) :
    pending X l r f b (j+1) xs =
      records l r f xs (picks f b j xs (sorted l xs W)) ++ pending X l r f b j xs := by
  unfold pending records
  rw [picked_eq h hl]
  simp only [jobs,next_line,tasks,List.flatMap_cons,Recover.payload,List.flatMap_append]

theorem full_len (X : Instance ℕ) (l r : ℕ → ℕ) (b : ℕ) (hf : ∀ i ∈ xs, f i < K) :
    (pending X l r f b K xs).length = 5*xs.length := by
  have hh := (Recover.jobs_perm (b:=b) X hf).length_eq
  rw [List.length_map] at hh
  rw [pending,Recover.payload_length,hh]

end DSA.RAM.UnitHeap.Recovery
