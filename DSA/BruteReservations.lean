/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BruteFamily
public import DSA.BrutePrefix

@[expose] public section

namespace DSA.Brute
open Machine Machine.SweepTape

/-! The address menu allows explicit pairs of cuts on the finest
grid. Reserving the entire block of 8S cells is legal even when
the rounded height is strictly smaller than the block. -/

open Parameters Address
variable {D : ℕ} (hd : 1024 ≤ D)

def boundary (k : ℕ) (h : k ≤ countJobs D) : Cut D :=
  ⟨k*width D,Nat.lt_succ_iff.mpr ((Nat.mul_le_mul_right _ h).trans_eq (count_exact hd))⟩

def reservation (i : Fin (countJobs D)) : Choice D :=
  .inr (boundary hd i.val i.isLt.le,boundary hd (i.val+1) i.isLt)

theorem cut_eq (k : ℕ) (h : k ≤ countJobs D) :
    cut (boundary hd k h) = k/(countJobs D:ℚ) := by
  have hn : (0:ℚ) < countJobs D := Nat.cast_pos.mpr (positive hd)
  have hw : (0:ℚ) < width D := Nat.cast_pos.mpr (Nat.mul_pos (by decide)
    (Trial.scale_pos_base hd))
  simp only [cut,boundary,Reserve.Scales.w,← count_exact hd,Nat.cast_mul]
  field_simp

theorem eligible (i j : Fin (countJobs D)) :
    legal ((trial hd).rounded.height i) (reservation hd j) := by
  refine ⟨rounded_low hd i,?_⟩
  rw [cut_eq,cut_eq,Nat.cast_add,Nat.cast_one,add_div]
  exact add_le_add_right (rounded_high hd i) _

theorem below {i j : Fin (countJobs D)} (h : i < j) :
    (span (reservation hd i)).hi ≤ (span (reservation hd j)).lo := by
  unfold reservation
  rw [span,span]
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (main_pos D).le
  rw [cut_eq,cut_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

theorem compatible {i j : Fin (countJobs D)} (h : i ≠ j) :
    ok (reservation hd i) (reservation hd j) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact .inl (below hd h)
  exact .inr (.inl (below hd h))

noncomputable def index (i : Fin (countJobs D)) := code (reservation hd i)

theorem injective : Function.Injective (index hd) := by
  intro i j h
  have e := congrArg (decode D) h
  simp only [index,decode_code,reservation,Sum.inr.injEq,Prod.mk.injEq] at e
  have hi := congrArg (cut (D := D)) e.1
  rw [cut_eq,cut_eq] at hi
  have hp := Nat.cast_pos (α := ℚ) |>.mpr (positive hd)
  exact Fin.ext (Nat.cast_injective (R := ℚ) ((div_left_inj₀ hp.ne').mp hi))

theorem all_orders (π : Equiv.Perm (Fin (countJobs D))) :
    (layout hd (trial hd).rounded).Admissible (trial hd).rounded (cap D) (index hd ∘ π) := by
  apply Address.admissible hd _ (reservation hd ∘ π)
  · exact fun i => eligible hd i (π i)
  · exact fun _ _ hn _ => compatible hd (π.injective.ne hn)
  intro t c
  simpa [reservation] using budget_nonneg hd c

theorem many (a : ℕ)
    (hp : (cap D + 1)^Trial.activeBound D ≤ a) :
    let Z := (trial hd).rounded
    let l := List.finRange (countJobs D)
    let s := program Z (layout hd Z) (cap D) a l
    ∃ seen j, Z.arrivals l = List.reverse seen ++ [j] ∧
      (countJobs D).factorial ≤ (states s (item Z j)).card := by
  let Z := (trial hd).rounded
  let l := List.finRange (countJobs D)
  have hl (i) : i ∈ l := List.mem_finRange _
  have hn : (Z.arrivals l).reverse ≠ [] := by
    intro he
    have hh := List.mem_reverse.mpr (Z.mem_arrivals.mpr (hl ⟨0,positive hd⟩))
    rw [he] at hh
    contradiction
  obtain ⟨j,seen,he⟩ := List.exists_cons_of_ne_nil hn
  have hs : Z.arrivals l = seen.reverse ++ [j] := by
    simpa using congrArg List.reverse he
  refine ⟨seen,j,hs,?_⟩
  have hk (t) : (Z.live t).card ≤ Trial.activeBound D :=
    (Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans (active hd))
  exact perm_count Z _ _ (List.nodup_finRange _) hl hk hp meet (index hd)
    (injective hd) (all_orders hd) _ _ hs

end DSA.Brute
