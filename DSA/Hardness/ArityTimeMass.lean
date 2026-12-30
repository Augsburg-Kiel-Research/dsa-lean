/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeActive

@[expose] public section

/-!
# Load of the long division at each snapshot

At an ordinary stage, the one unit missing from the terminal is
present in exactly one of the new requests. At the final stage
the terminal has departed and the table is the ordinary one.
-/

namespace DSA.Hardness.Arity
open Finset
open Spacing.Division (Kind live)
open Spacing.Division.Kind
open Head.Timed (job due fixed atTime height)

variable {r : ℕ}

theorem terminal_fixed (i : Stage r) :
    terminal (r := r) ∈ fixed i ↔ i.val < iters r := by
  simp [terminal,fixed,job,due,Fin.lt_def,-Fin.val_fin_lt]

theorem fixed_mass (hr : 7 ≤ r ∧ r%2=1) (i : Stage r) :
    63 + bonus i + ∑ p ∈ fixed i, units p = 21*r := by
  have adj (p : Piece r) (hp : p ∈ fixed i) :
      units p + (if p = terminal then 1 else 0) = height 3 p := by
    simp only [fixed, mem_union, mem_image, mem_Iio, mem_Ioi] at hp
    rcases hp with (⟨j,_,rfl⟩ | ⟨j,_,rfl⟩) | ⟨j,_,rfl⟩
    · simp [job,terminal,due,units,size,height,Head.Timed.units,Spacing.Division.size]
    · simp [job,terminal,due,units,size,height,Head.Timed.units,Spacing.Division.size]
    · simp only [terminal,due,units,bonus,height,Head.Timed.units,Sum.inr.injEq,Sum.inl.injEq,
        Fin.ext_iff,Fin.val_last]
      split_ifs <;> omega
  have he := sum_congr (s₁ := fixed i) rfl adj
  simp only [sum_add_distrib, sum_ite_eq', terminal_fixed] at he
  have h := Head.Timed.fixed_load i 3
  rw [Head.Timed.peak, width hr] at h
  unfold bonus
  rw [← he] at h
  change 63 + (_ + _) = r * 21 at h
  rw [Nat.mul_comm r] at h
  exact (by rw [Nat.add_assoc,Nat.add_comm (if i.val < iters r then 1 else 0)]; exact h)

theorem batch_mass (i : Stage r) (z : Fin 5) :
    ∑ p ∈ (live z).image (part i), units p = 63 + bonus i := by
  have inj : Function.Injective (part i) := fun k l e => by simpa [part, job] using e
  rw [sum_image inj.injOn]
  change ∑ k ∈ live z, size i k = _
  fin_cases z <;> simp [live,size] <;> omega

theorem mass (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) (ht : t ≤ 5*(iters r+1)) :
    ∑ p ∈ atTime (iters r+1) t, units p = 21*r := by
  by_cases hz : t = 0
  · let i : Stage r := ⟨0,by omega⟩
    rw [show t = 5*i.val from hz, Head.Timed.before, sum_insert,
      sum_insert (Head.Timed.due_not_mem i)]
    · change units (current i) + (units (due i) + _) = _
      rw [current_size]
      change 22 + (41 + bonus i + _) = _
      have := fixed_mass hr i
      omega
    · rw [mem_insert]
      exact not_or.mpr ⟨Head.Timed.current_ne i,Head.Timed.current_not_mem i⟩
  let i : Stage r := ⟨(t-1)/5,by omega⟩
  let z : Fin 5 := ⟨(t-1)%5,by omega⟩
  have he : t = 5*i.val+1+z.val := by dsimp [i,z]; omega
  have hd : Disjoint ((live z).image (part i)) (fixed i) := by
    refine disjoint_left.mpr ?_
    intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    exact Head.Timed.job_not_mem i k
  rw [he,during,sum_union hd,batch_mass,fixed_mass hr]

end DSA.Hardness.Arity
