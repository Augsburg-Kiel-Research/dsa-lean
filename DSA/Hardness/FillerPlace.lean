/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Filler
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
# Placing the optional unit requests

Assign the extra jobs of each slot to unused integral cells in increasing
address order. Their one-slot lifetimes allow each slot to be considered
independently. The construction works in every strip of height at least
the target load, and preserves every address of the original jobs.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J : Type} [Fintype J] (P : Prefix J) (K : ℕ) {H : ℕ} {y : J → ℕ}

def vacant (y : J → ℕ) (H t : ℕ) := range H \ P.occupied y t

theorem vacant_count (hk : K ≤ H) (hp : P.Packed y H) (t : ℕ) :
    P.extraCount K t ≤ (P.vacant y H t).card := by
  have eq := hp.occupied_load t
  rw [P.load_nat, Nat.cast_inj] at eq
  rw [vacant, card_sdiff_of_subset (hp.occupied_subset t), card_range, eq, extraCount]
  exact Nat.sub_le_sub_right hk _

/-- Assign a unit cell to a single filler. -/
def fillerCell (hk : K ≤ H) (hp : P.Packed y H) (e : P.Extra K) : ℕ :=
  (P.vacant y H e.1.val).orderEmbOfFin rfl
    (Fin.castLE (P.vacant_count K hk hp e.1.val) e.2)

theorem fillerCell_mem (hk : K ≤ H) (hp : P.Packed y H) (e : P.Extra K) :
    P.fillerCell K hk hp e < H ∧ P.fillerCell K hk hp e ∉ P.occupied y e.1.val := by
  have hit : P.fillerCell K hk hp e ∈ P.vacant y H e.1.val := orderEmbOfFin_mem _ _ _
  exact ⟨mem_range.mp (mem_sdiff.mp hit).1, (mem_sdiff.mp hit).2⟩

theorem fillerCell_injective (hk : K ≤ H) (hp : P.Packed y H) (t : Fin (P.T+1)) :
    Function.Injective (fun i => P.fillerCell K hk hp ⟨t,i⟩) := by
  intro i j e
  have he := ((P.vacant y H t.val).orderEmbOfFin rfl).injective e
  have hval := congrArg Fin.val he
  exact Fin.ext hval

/-- Extra jobs preserve an integral placement in any strip of height H
at least K. In particular there is no need to change the old addresses. -/
theorem fill_place (hk : K ≤ H) (hp : P.Packed y H) :
    (P.fill K).Packed (Sum.elim y (P.fillerCell K hk hp)) H := by
  let c := P.fillerCell K hk hp
  have cross (j : J) (e : P.Extra K) (hm : (P.fill K).input.Meet (.inl j) (.inr e)) :
      y j + P.height j ≤ c e ∨ c e + 1 ≤ y j := by
    have act : P.Active j e.1.val := by
      change ((P.start j : ℚ) < ((e.1.val+1 : ℕ) : ℚ) ∧ (e.1.val : ℚ) < P.stop j) at hm
      simp only [Nat.cast_lt] at hm
      unfold Active
      omega
    have free : c e ∉ P.occupied y e.1.val := (P.fillerCell_mem K hk hp e).2
    by_contra! h
    exact free (mem_occupied.mpr ⟨j,act,by omega,by omega⟩)
  have different (e e' : P.Extra K) (ne : e ≠ e')
      (hm : (P.fill K).input.Meet (.inr e) (.inr e')) : c e ≠ c e' := by
    obtain ⟨t,i⟩ := e
    obtain ⟨u,j⟩ := e'
    change ((t.val : ℚ) < ((u.val+1 : ℕ) : ℚ) ∧ (u.val : ℚ) < ((t.val+1 : ℕ) : ℚ)) at hm
    simp only [Nat.cast_lt] at hm
    have eq : t = u := Fin.ext (by omega)
    subst u
    intro same
    have := P.fillerCell_injective K hk hp t same
    exact ne (by rw [this])
  apply (P.fill K).integral.fits (ids := univ.toList) (x := Sum.elim y c) (by simp)
  constructor
  · rintro (j | e) _
    · exact hp.top_nat j
    · exact (P.fillerCell_mem K hk hp e).1
  · rintro (i | e) _ (j | e') _ ne hm
    · have h := hp.sep i j (fun eq => ne (congrArg Sum.inl eq)) hm
      rw [P.integral i, P.integral j, Rat.cast_natCast, Rat.cast_natCast] at h
      change y i + P.height i ≤ y j ∨ y j + P.height j ≤ y i
      exact_mod_cast h
    · exact cross i e' hm
    · exact (cross j e ((P.fill K).input.meet_symm hm)).symm
    · have hn := different e e' (fun eq => ne (congrArg Sum.inr eq)) hm
      change c e + 1 ≤ c e' ∨ c e' + 1 ≤ c e
      omega

theorem fill_packed (hp : P.Packed y K) : ∃ z, (P.fill K).Packed z K :=
  ⟨_,P.fill_place K le_rfl hp⟩

/-- At the original peak load, filling leaves the entire set of feasible
real heights unchanged. The reverse implication first floors a packing. -/
theorem fill_feasible_iff (hk : P.input.peak = K) (R : ℝ) :
    (P.fill K).input.Feasible R ↔ P.input.Feasible R := by
  refine ⟨P.fill_project K, ?_⟩
  rintro ⟨z,hz⟩
  have ge := hz.peak_le
  rw [hk, Rat.cast_natCast] at ge
  have hp : P.Packed (fun j => ⌊z j⌋₊) ⌊R⌋₊ :=
    P.integral.fits (ids := univ.toList) (by simp) (P.integral.floor hz _)
  have fit := P.fill_place K (Nat.le_floor ge) hp
  exact ⟨_, fit.mono (Nat.floor_le hz.nonneg)⟩

/-- Constant load also holds between the integer endpoints, throughout
the declared horizon. -/
theorem fill_load_rat (hk : P.input.peak = K) {t : ℚ}
    (ht : 0 ≤ t) (he : t < ((P.T+1 : ℕ) : ℚ)) :
    (P.fill K).input.load t = K := by
  let S := P.fill K
  have eq : S.input.live t = S.input.live ⌊t⌋₊ := by
    ext j
    rw [Instance.mem_live, Instance.mem_live, S.active_iff]
    change ((S.start j : ℚ) ≤ t ∧ t < S.stop j) ↔
      (S.start j ≤ ⌊t⌋₊ ∧ ⌊t⌋₊ < S.stop j)
    rw [Nat.le_floor_iff ht, Nat.floor_lt ht]
  have bound : ⌊t⌋₊ ≤ P.T := Nat.le_of_lt_succ ((Nat.floor_lt ht).mpr he)
  change S.input.load t = _
  rw [Instance.load, eq]
  exact P.fill_full K hk _ bound

end DSA.Hardness.Prefix
