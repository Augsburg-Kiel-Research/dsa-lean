/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Census
public import DSA.Hardness.SnapshotTime

@[expose] public section

/-!
# Room contents at a checkpoint

The timed requests active at the checkpoint are in bijection with pairs
of a role and a rank. Restricting this bijection to one room gives its
actual count and load without prescribing which requests occupy it.
-/

namespace DSA.Hardness.Calendar
open Finset

variable {m : ℕ} (C : Calendar m)

theorem live_image (n : ℕ) (hn : n ≤ C.last) :
    C.tape.input.live (C.checkpoint n) =
      univ.image (fun p : Fin 4 × Fin m => C.current n p.1 p.2) := by
  ext i
  rw [Instance.mem_live, Prefix.active_iff, mem_image]
  constructor
  · intro hi
    exact ⟨(C.role i,C.rank i),mem_univ _,(C.current_unique n hn i hi).symm⟩
  · rintro ⟨⟨a,x⟩,_,rfl⟩
    exact C.current_live n hn a x

theorem live_card (n : ℕ) (hn : n ≤ C.last) :
    (C.tape.input.live (C.checkpoint n)).card = 4*m := by
  rw [C.live_image n hn, card_image_of_injective _ (C.current_injective n), card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem live_sum (n : ℕ) (hn : n ≤ C.last) (v : C.Job → ℕ) :
    (∑ i ∈ C.tape.input.live (C.checkpoint n), v i) =
      ∑ a, ∑ x, v (C.current n a x) := by
  rw [C.live_image n hn, sum_image (C.current_injective n).injOn, Fintype.sum_prod_type]

theorem present_sum (f : Finset C.Job) (n : ℕ) (hn : n ≤ C.last) (v : C.Job → ℕ) :
    (∑ i ∈ C.tape.present f (C.checkpoint n), v i) =
      ∑ a, ∑ x ∈ C.ranks f n a, v (C.current n a x) := by
  classical
  rw [Prefix.present, sum_filter, C.live_sum n hn]
  simp only [ranks, sum_filter]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro x
  by_cases h : C.current n a x ∈ f <;> simp [h]

theorem present_card (f : Finset C.Job) (n : ℕ) (hn : n ≤ C.last) :
    (C.tape.present f (C.checkpoint n)).card = ∑ a, C.count f n a := by
  rw [card_eq_sum_ones, C.present_sum f n hn]
  exact Fintype.sum_congr _ _ fun a => (card_eq_sum_ones (C.ranks f n a)).symm

theorem present_height (f : Finset C.Job) (n : ℕ) (hn : n ≤ C.last)
    (H : Fin 4 → ℕ) (hh : ∀ a x, C.tape.height (C.current n a x) = H a) :
    (∑ i ∈ C.tape.present f (C.checkpoint n), C.tape.height i) =
      ∑ a, C.count f n a * H a := by
  rw [C.present_sum f n hn]
  apply Fintype.sum_congr
  intro a
  exact sum_const_nat (fun x _ => hh a x)

/-- During a step each role and rank still has a unique live job, though
some of them have changed already and others have yet to change. -/
theorem during_image (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (hd : d < C.span (n+1)) :
    C.tape.input.live (C.time (n+1) + d : ℕ) =
      univ.image (fun p : Fin 4 × Fin m => C.during n d p.1 p.2) := by
  ext i
  rw [Instance.mem_live, Prefix.active_iff, mem_image]
  constructor
  · intro hi
    exact ⟨(C.role i,C.rank i),mem_univ _,((C.during_iff n hn d hd i).mp hi).symm⟩
  · rintro ⟨⟨a,x⟩,_,rfl⟩
    exact C.during_live n hn d hd a x

theorem during_card (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (hd : d < C.span (n+1)) :
    (C.tape.input.live (C.time (n+1) + d : ℕ)).card = 4*m := by
  rw [C.during_image n hn d hd, card_image_of_injective _ (C.during_injective n d), card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem during_sum (n : ℕ) (hn : n+1 ≤ C.last) (d : ℕ) (hd : d < C.span (n+1))
    (v : C.Job → ℕ) :
    (∑ i ∈ C.tape.input.live (C.time (n+1) + d : ℕ), v i) =
      ∑ a, ∑ x, v (C.during n d a x) := by
  rw [C.during_image n hn d hd, sum_image (C.during_injective n d).injOn,
    Fintype.sum_prod_type]

theorem during_present (f : Finset C.Job) (n : ℕ) (hn : n+1 ≤ C.last)
    (d : ℕ) (hd : d < C.span (n+1)) (v : C.Job → ℕ) :
    (∑ i ∈ C.tape.present f (C.time (n+1) + d), v i) =
      ∑ a, ∑ x, if C.during n d a x ∈ f then v (C.during n d a x) else 0 := by
  classical
  rw [Prefix.present, sum_filter, C.during_sum n hn d hd]
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro x
  by_cases h : C.during n d a x ∈ f <;> simp [h]

end DSA.Hardness.Calendar
