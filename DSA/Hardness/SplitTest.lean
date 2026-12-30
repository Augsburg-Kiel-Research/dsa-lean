/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Reduction
public import DSA.Hardness.SplitTestColor
public import DSA.Hardness.SplitTestPlace

@[expose] public section

/-!
## An optimal split packing independent of the matching

Every test request splits into units once the cutoff reaches the largest
test height. Color the units in the released rooms, retain the original
alternating prefix, and partition its short requests in place. The
construction also works when the original instance is filled to constant
load before splitting.
-/

namespace DSA.Hardness.Calendar

variable {m : ℕ} (C : Calendar m) (c : ℕ)

/-- Enumerate the pieces by issuing step, role, rank and cell index. -/
def partsList : List (C.tape.Parts c) :=
  (List.finRange (C.last+1)).flatMap fun t =>
    (List.finRange 4).flatMap fun a =>
      if h : C.replace t.val a = true then
        (List.finRange m).flatMap fun x =>
          let j : C.Job := ⟨(t,a,x), h⟩
          (List.finRange (C.tape.copies c j)).map fun k => ⟨j,k⟩
      else []

theorem partsList_all (i : C.tape.Parts c) : i ∈ C.partsList c := by
  obtain ⟨⟨⟨t,a,x⟩,h⟩,k⟩ := i
  refine List.mem_flatMap.mpr ⟨t, by simp, List.mem_flatMap.mpr ⟨a, by simp, ?_⟩⟩
  change C.replace t.val a = true at h
  rw [dite_eq_left h]
  exact List.mem_flatMap.mpr ⟨x, by simp, List.mem_map.mpr ⟨k,by simp,rfl⟩⟩

end DSA.Hardness.Calendar

namespace DSA.Hardness.Prefix

theorem split_optimal {J : Type} [Fintype J] (P : Prefix J) (c : ℕ)
    {K : ℕ} (peak : P.input.peak = K) {y : P.Parts c → ℕ}
    (packed : (P.splitAt c).Packed y K) :
    (P.splitAt c).input.Optimal (fun j => (y j : ℝ)) K := by
  refine ⟨packed, ?_⟩
  rintro T ⟨_,h⟩
  have bound := h.peak_le
  rwa [P.split_peak, peak, Rat.cast_natCast] at bound

namespace Scale
open Tests Finset

variable {m q ℓ L z K c : ℕ} (p : Scale m ℓ L z K)
    {v W : Fin 3 → Fin m → Fin q}

theorem suffix_short (hc : 210*L+1 ≤ c) (i : (p.tests v W).Job) :
    (p.tests v W).tape.height i ≤ c :=
  (compile_bounds _ _ _ _ _ i).2.trans hc

/-- Given any list covering the suffix pieces, compute their rooms and
offsets without using an assignment to the source formula. -/
def splitRooms (hw : Lists v W) (hc : 210*L+1 ≤ c)
    (xs : List ((p.tests v W).tape.Parts c)) (all : ∀ i, i ∈ xs) :
    ((p.tests v W).tape.splitAt c).Layout m (4*(210*L)) :=
  (p.tests v W).tape.splitLayout xs all (by have := p.pos; omega)
    (p.suffix_short hc) (p.test_peak hw).le

/-- Addresses for all pieces, including any newly split prefix jobs. -/
def splitCells (hw : Lists v W) (hc : 210*L+1 ≤ c)
    (xs : List ((p.tests v W).tape.Parts c)) (all : ∀ i, i ∈ xs) :
    (p.reduction v W).Parts c → ℕ :=
  p.front.P.spliceCells (p.tests v W).tape c
    (Sum.elim p.front.y (p.splitRooms hw hc xs all).bottom)

theorem splitCells_packed (hw : Lists v W) (hc : 210*L+1 ≤ c)
    (xs : List ((p.tests v W).tape.Parts c)) (all : ∀ i, i ∈ xs) :
    ((p.reduction v W).splitAt c).Packed (p.splitCells hw hc xs all) K := by
  have eq : K = (2*m-1)*(4*(210*L)) := by rw [p.peak]; ring
  have front : p.front.P.Packed p.front.y ((2*m-1)*(4*(210*L))) := by
    rw [eq.symm.trans p.cap]
    exact p.spec.fits
  have grid : p.front.P.Grid (4*(210*L)) p.front.y := by
    rw [show 4*(210*L) = 7*(120*L) by omega]
    exact p.spec.grid
  have h := (p.splitRooms hw hc xs all).embed_grid p.uniform grid front
  rw [← eq] at h
  exact p.front.P.split_splice _ _ h

/-- The packing function uses only the explicit instance data. -/
def splitAddress (hw : Lists v W) (hc : 210*L+1 ≤ c) :
    (p.reduction v W).Parts c → ℕ :=
  p.splitCells hw hc ((p.tests v W).partsList c) ((p.tests v W).partsList_all c)

theorem splitAddress_packed (hw : Lists v W) (hc : 210*L+1 ≤ c) :
    ((p.reduction v W).splitAt c).Packed (p.splitAddress hw hc) K :=
  p.splitCells_packed hw hc ((p.tests v W).partsList c) ((p.tests v W).partsList_all c)

theorem split_packed (hw : Lists v W) (hc : 210*L+1 ≤ c) :
    ∃ y, ((p.reduction v W).splitAt c).Packed y K :=
  ⟨_, p.splitAddress_packed hw hc⟩

/-- The constant-load variant uses the same original addresses and
assigns each extra unit to a vacant cell of its own slot. -/
def splitFillAddress (hw : Lists v W) (hc : 210*L+1 ≤ c) :
    ((p.reduction v W).fill K).Parts c → ℕ :=
  (p.reduction v W).fillCells c K le_rfl (p.splitAddress_packed hw hc)

theorem splitFillAddress_packed (hw : Lists v W) (hc : 210*L+1 ≤ c) :
    (((p.reduction v W).fill K).splitAt c).Packed (p.splitFillAddress hw hc) K :=
  (p.reduction v W).fillCells_packed c K le_rfl (p.splitAddress_packed hw hc)

theorem split_fill_packed (hw : Lists v W) (hc : 210*L+1 ≤ c) :
    ∃ y, (((p.reduction v W).fill K).splitAt c).Packed y K :=
  ⟨_, p.splitFillAddress_packed hw hc⟩

/-- An optimal packing exists for both variants, also in a No instance. -/
theorem split_optima (hw : Lists v W) (hc : 210*L+1 ≤ c) :
    (∃ y, ((p.reduction v W).splitAt c).input.Optimal y K) ∧
    (∃ y, (((p.reduction v W).fill K).splitAt c).input.Optimal y K) := by
  obtain ⟨_,h⟩ := p.split_packed hw hc
  obtain ⟨_,hf⟩ := p.split_fill_packed hw hc
  have peak := p.actual_peak hw
  exact ⟨⟨_, split_optimal _ _ peak h⟩,
    ⟨_, split_optimal _ _ ((p.reduction v W).fill_peak K peak) hf⟩⟩

include p in
theorem split_cutoff : 210*L+1 ≤ 211*Nat.clog 2 K := by
  obtain ⟨hl, _, hlo, _⟩ := peak_bounds p.size p.bits p.peak
  have hm : m ≤ K := (Nat.le_mul_of_pos_left _ (show 0 < 840*L by omega)).trans hlo
  have h : L ≤ Nat.clog 2 K := by
    rw [p.bits]
    exact Nat.clog_le_of_le_pow (hm.trans (Nat.le_pow_clog (by decide) K))
  omega

theorem split_log (hw : Lists v W) :
    ∃ y, ((p.reduction v W).splitAt (211*Nat.clog 2 K)).Packed y K :=
  p.split_packed hw p.split_cutoff

theorem split_size (hw : Lists v W) (c : ℕ) :
    Fintype.card ((p.reduction v W).Parts c) ≤
      ((56*L+25)*m+3^z-7) * (1680*m*L) := by
  have hi := (peak_bounds p.size p.bits p.peak).2.2.2.1
  apply ((p.reduction v W).split_card_le c (p.actual_peak hw).le).trans
  exact Nat.mul_le_mul (p.dimensions v W).1.le hi

end Scale
end DSA.Hardness.Prefix
