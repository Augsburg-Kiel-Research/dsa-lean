/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SnapshotTime

@[expose] public section

/-!
# Event order in a room

When a single role changes, compare its old departure delay with
its new arrival delay. If the arrival came first, one request of
each old role would still be present at that slot. The arriving job
would then occupy a fifth place.
-/

namespace DSA.Hardness.Calendar
open Finset

variable {m : ℕ} (C : Calendar m) (f : Finset C.Job) {U n : ℕ}

/-- A room of height 4U cannot simultaneously contain five requests
of heights at least U-1 when U is at least six. -/
theorem present_le_four (hu : 6 ≤ U) (low : ∀ i, U-1 ≤ C.tape.height i)
    (cap : ∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ 4*U) (t : ℕ) :
    (C.tape.present f t).card ≤ 4 := by
  have bound : (C.tape.present f t).card * (U-1) ≤ 4*U := by
    rw [← sum_const_nat (s := C.tape.present f t) (f := fun _ => U-1)
      (m := U-1) (fun _ _ => rfl)]
    exact (sum_le_sum (fun i _ => low i)).trans (cap t)
  by_contra! h
  have := (Nat.mul_le_mul_right (U-1) h).trans bound
  omega

/-- This version only uses a bound on the number of simultaneous
requests. The actual heights can vary freely. -/
theorem delay_order_of_card (cap : ∀ t, (C.tape.present f t).card ≤ 4)
    (hn : n+1 ≤ C.last) (a : Fin 4)
    (single : ∀ b, C.replace (n+1) b = true ↔ b = a)
    (x y : Fin m) (hx : C.current n a x ∈ f) (hy : C.current (n+1) a y ∈ f)
    (others : ∀ b : Fin 4, b ≠ a → ∃ z, C.current n b z ∈ f) :
    C.delay (n+1) a x ≤ C.delay (n+1) a y := by
  by_contra! h
  let d := C.delay (n+1) a y
  let t := C.time (n+1) + d
  have hd : d < C.span (n+1) := C.early _ _ _
  have exists_old (b : Fin 4) : ∃ z, C.current n b z ∈ f ∧ (b = a → z = x) := by
    by_cases e : b = a
    · subst b
      exact ⟨x,hx,fun _ => rfl⟩
    · obtain ⟨z,hz⟩ := others b e
      exact ⟨z,hz,fun h => (e h).elim⟩
  choose z hz hz' using exists_old
  let old := fun b => C.current n b (z b)
  have old_inj : Function.Injective old := by
    intro b c e
    simpa [old] using congrArg C.role e
  have still (b : Fin 4) : old b ∈ C.tape.present f t := by
    refine C.tape.mem_present.mpr ⟨?_,hz b⟩
    have wait : ¬ (C.replace (n+1) b = true ∧ C.delay (n+1) b (z b) ≤ d) := by
      rintro ⟨hr,le⟩
      have e := (single b).mp hr
      rw [hz' b e, e] at le
      exact (not_le_of_gt h) le
    have live := C.during_live n hn d hd b (z b)
    rw [during, ite_eq_right wait] at live
    exact live
  have hr := (single a).mpr rfl
  have arrives : C.current (n+1) a y ∈ C.tape.present f t := by
    refine C.tape.mem_present.mpr ⟨?_,hy⟩
    have live := C.during_live n hn d hd a y
    rw [during, ite_eq_left (And.intro hr le_rfl)] at live
    exact live
  have fresh : C.current (n+1) a y ∉ univ.image old := by
    intro hmem
    obtain ⟨b,_,e⟩ := mem_image.mp hmem
    have hstep : C.step (old b) ≤ n := C.step_current_le _ _ _
    rw [e, C.current_eq _ hn _ _ hr] at hstep
    omega
  have sub : insert (C.current (n+1) a y) (univ.image old) ⊆ C.tape.present f t :=
    insert_subset arrives (image_subset_iff.mpr (fun b _ => still b))
  have count := (card_le_card sub).trans (cap t)
  rw [card_insert_of_notMem fresh, card_image_of_injective _ old_inj,
    card_univ, Fintype.card_fin] at count
  omega

theorem delay_order (hu : 6 ≤ U) (low : ∀ i, U-1 ≤ C.tape.height i)
    (cap : ∀ t, (∑ i ∈ C.tape.present f t, C.tape.height i) ≤ 4*U)
    (hn : n+1 ≤ C.last) (a : Fin 4)
    (single : ∀ b, C.replace (n+1) b = true ↔ b = a)
    (x y : Fin m) (hx : C.current n a x ∈ f) (hy : C.current (n+1) a y ∈ f)
    (others : ∀ b : Fin 4, b ≠ a → ∃ z, C.current n b z ∈ f) :
    C.delay (n+1) a x ≤ C.delay (n+1) a y :=
  C.delay_order_of_card f (C.present_le_four f hu low cap) hn a single x y hx hy others

end DSA.Hardness.Calendar
