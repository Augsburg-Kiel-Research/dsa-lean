/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMComponents

@[expose] public section

/-!
# Connecting the recovery stream to the auxiliary bands
-/
namespace DSA.RAM.Recover
open Block Box.Fast
open scoped DSA.RAM.Block
variable {b n i j d k W : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {gs : List (List ℕ)}

def lines (b : ℕ) (c : ℕ → ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | n+1, xs =>
    let p : ℕ → Bool := fun i => decide (c i / b = n)
    xs.filter p :: lines b c n (xs.filter fun i => !p i)

theorem lines_eq (X : Instance ℕ) (b : ℕ) (c : ℕ → ℕ) (n : ℕ) (xs : List ℕ) :
    (lines b c n xs).flatMap (components X) = layers X b c n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [lines,layers]
    simp only [List.flatMap_cons,ih]

theorem lines_perm (h : ∀ i ∈ xs, c i / b < n) :
    (lines b c n xs).flatten.Perm xs := by
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by
      by_contra ht
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs ht
      exact Nat.not_lt_zero _ (h i hi)
    rw [he];exact List.Perm.refl _
  | succ n ih =>
    let p : ℕ → Bool := fun i => decide (c i / b = n)
    have hh : ∀ i ∈ xs.filter (fun i => !p i), c i / b < n := by
      intro i hi
      simp [p] at hi
      have := h i hi.1
      omega
    rw [lines,List.flatten_cons]
    exact ((ih hh).append_left _).trans (List.filter_append_perm p _)

theorem labels (gs : List (List ℕ)) : (tasks gs).map Prod.snd = gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [tasks] at ih
    rw [tasks,List.flatMap_cons,List.map_append,ih,List.flatten_cons]
    cases g <;> simp [line,tailJobs,Function.comp_def]

def jobs (X : Instance ℕ) (b : ℕ) (c : ℕ → ℕ) (n : ℕ) (xs : List ℕ) :=
  tasks (lines b c n ((Box.byStart X).sort xs))

theorem jobs_perm (X : Instance ℕ) (h : ∀ i ∈ xs, c i < n) :
    ((jobs X b c n xs).map Prod.snd).Perm xs := by
  have hp := (Box.byStart X).perm xs
  rw [jobs,labels]
  exact (lines_perm (fun i hi => (Nat.div_le_self _ _).trans_lt
    (h _ (hp.mem_iff.mp hi)))).trans hp

theorem jobs_eq (h : Ranked X l r) (b n : ℕ) (c : ℕ → ℕ) (xs : List ℕ) :
    output l r c b 0 0 (jobs X b c n xs) =
      code c b 1 (auxiliary X b c n xs) := by
  rw [jobs,groups_eq h,lines_eq];rfl

end DSA.RAM.Recover
