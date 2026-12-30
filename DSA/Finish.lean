/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Check

@[expose] public section

/-!
# Integral addresses on integral inputs

The final pass examines just the given heights. It rounds all addresses down
when the heights are integers. This works even if the comparison uses real
addresses and the height certificate is fractional.
-/

namespace DSA.Machine

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def whole (r : Row) : Bool := decide ((r.2.2.floor : ℚ) = r.2.2)

def finish (p : List Row × List ℚ) : List ℚ :=
  if p.1.all whole then p.2.map (fun q => (q.floor : ℚ)) else p.2

variable {n : ℕ} (X : Instance (Fin n))

theorem whole_iff : (rows X).all whole ↔ ∃ h, X.Integral h := by
  simp only [rows, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, whole, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun i => (X.height i).floor.toNat, fun i => ?_⟩
    have hn : 0 ≤ (X.height i).floor := Int.floor_nonneg.mpr (X.pos i).le
    rw [← h i, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
  · rintro ⟨h,hh⟩ i
    rw [hh i, ← Int.cast_natCast, Rat.floor_intCast]

theorem floor_real (q : ℚ) (hq : 0 ≤ (q : ℝ)) : (q.floor : ℚ) = (⌊(q : ℝ)⌋₊ : ℚ) := by
  have he : ⌊(q : ℝ)⌋ = q.floor := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact_mod_cast (show (q.floor : ℚ) ≤ q from Int.floor_le q)
    · exact_mod_cast (show q < (q.floor : ℚ) + 1 from Int.lt_floor_add_one q)
  rw [← he, ← Int.natCast_floor_eq_floor hq, Int.cast_natCast]

theorem finish_correct {y : Fin n → ℚ} {r H : ℝ} (hy : X.Approx r (fun i => (y i : ℝ)) H) :
    ∃ z : Fin n → ℚ, finish (rows X, List.ofFn y) = List.ofFn z ∧
      X.Approx r (fun i => (z i : ℝ)) H ∧
      ((∃ h, X.Integral h) → ∀ i, ∃ b : ℕ, z i = b) := by
  unfold finish
  split
  next h =>
    obtain ⟨v,hv⟩ := (whole_iff X).mp h
    refine ⟨fun i => ↑⌊(y i : ℝ)⌋₊, ?_, ⟨?_, hy.2⟩, fun _ i => ⟨_,rfl⟩⟩
    · rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => floor_real _ (hy.1.bottom i))
    · simp only [Rat.cast_natCast]
      exact hv.floor_fits hy.1
  next h => exact ⟨y,rfl,hy,fun hh => (h ((whole_iff X).mpr hh)).elim⟩

theorem whole_time : ComputableInPolyTime whole rowCode encBool := by
  have hh := (snd encRat encRat).comp (snd encRat (encProd encRat encRat))
  exact rat_eq' ((rat_intCast.comp rat_floor).comp hh) hh

theorem finish_time : ComputableInPolyTime finish (encProd (encList rowCode) outputCode)
    outputCode := by
  have hw := whole_time.comp (snd encRat rowCode)
  exact ComputableInPolyTime.ite (allWith hw (const 0) (fst _ _))
    ((map (rat_intCast.comp rat_floor)).comp (snd _ _)) (snd _ _)

end DSA.Machine
