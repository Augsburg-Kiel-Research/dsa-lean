/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.HeadTime
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
## Active requests of the timed head prefix

The permanent children of earlier iterations and the later waiting jobs
stay throughout each five-slot division. The old head, either the root or
the second child of the preceding division, and the due waiting job leave
at its first event.
-/

namespace DSA.Hardness.Head.Timed
open Finset
open Spacing.Division (Kind live)
open Spacing.Division.Kind

variable {h : ℕ}

theorem start_set (h : ℕ) :
    atTime h 0 = Insert.insert root (univ.image due) := by
  ext j
  rcases j with ⟨⟩ | i | ⟨i,k⟩
  · simp [root, Active, start, stop]
  · simp [root, due, Active, start, stop]
  · cases k <;> simp [root, due, Active, start, stop, birth]

theorem fixed_active (i : Fin h) (j : Id h) (hj : j ∈ fixed i)
    (t : ℕ) (hl : 5*i.val ≤ t) (hu : t ≤ 5*(i.val+1)) : Active j t := by
  simp only [fixed, mem_union, mem_image, mem_Iio, mem_Ioi] at hj
  rcases hj with (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) | ⟨p,hp,rfl⟩ <;>
    simp only [Active, job, due, start, stop, birth, death] <;> omega

theorem job_active (i : Fin h) (k : Kind) (z : Fin 5) (hk : k ∈ live z) :
    Active (job i k) (5*i.val + 1 + z.val) := by
  fin_cases z <;> simp [live] at hk
  · subst k
    simp [Active, job, start, stop, birth, death]
  · rcases hk with rfl | rfl <;> simp [Active, job, start, stop, birth, death]
  · rcases hk with rfl | rfl | rfl <;> simp [Active, job, start, stop, birth, death]; omega
  · rcases hk with rfl | rfl | rfl | rfl <;> simp [Active, job, start, stop, birth, death]; omega
  · rcases hk with rfl | rfl | rfl <;> simp [Active, job, start, stop, birth, death] <;> omega

theorem before (i : Fin h) :
    atTime h (5*i.val) = Insert.insert (current i) (Insert.insert (due i) (fixed i)) := by
  ext j
  rcases j with ⟨⟩ | p | ⟨p,k⟩
  · unfold current
    split <;> simp [Active, start, stop, root, job, due, fixed] <;> omega
  · unfold current
    split <;> simp [Active, start, stop, root, job, due, fixed] <;> omega
  · unfold current
    split <;> cases k <;> simp [Active, start, stop, root, job, due, fixed, birth, death] <;>
      first | omega | (simp only [Fin.ext_iff]; omega)

theorem after (i : Fin h) :
    atTime h (5*(i.val+1)) = Insert.insert (job i first)
      (Insert.insert (job i second) (Insert.insert (job i last) (fixed i))) := by
  ext j
  rcases j with ⟨⟩ | p | ⟨p,k⟩
  · simp [Active, start, stop, job, due, fixed]
  · simp [Active, start, stop, job, due, fixed]
  · cases k <;> simp [Active, start, stop, job, due, fixed, birth, death] <;> omega

end DSA.Hardness.Head.Timed
