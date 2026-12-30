/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireGridSchedule
public import DSA.Hardness.GridOutputSize
public import DSA.Hardness.WireRestricted

@[expose] public section

/-!
# Exact palettes of the two logarithmic grids

The tree starts with one root height. Each round adds the five
ordinary division heights in its current unit. The wall, block, and
test heights determine the rest of the palette.
-/

namespace DSA.Hardness.Wire.GridProgram
open Triples GridPadding Finset

def levels : ℕ → ℕ → Finset ℕ
  | 0,b => {7*b}
  | d+1,b => levels d (3*b) ∪ ({3,4,7,10,11} : Finset ℕ).image (· * b)

def smallSet (d : ℕ) :=
  let a := 42*3^d
  insert a (insert (4*a) (levels d 12 ∪ {18,24}))

def largeSet (d L : ℕ) :=
  let a := 420*L*3^d
  insert a (insert (4*a) (levels d (120*L) ∪ {210*L-1,210*L,210*L+1}))

def smallPalette (H : Finset ℕ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ H = smallSet d ∧ H.card = 5*d+5 ∧
    IsGreatest (H : Set ℕ) (4*(42*3^d))

def largePalette (H : Finset ℕ) : Prop :=
  ∃ d L : ℕ, 2 ≤ d ∧ L = Nat.clog 2 (d^2*(3^d+1)) ∧ H = largeSet d L ∧
    H.card = 5*d+6 ∧ IsGreatest (H : Set ℕ) (4*(420*L*3^d))

private theorem levels_eq {R : Type} [Fintype R] (r : R) (d : ℕ) {b : ℕ} (hb : 0 < b) :
    (Grid.build R d b hb).P.heights = levels d b := by
  induction d generalizing b with
  | zero =>
    apply Subset.antisymm (Grid.init_heights R hb)
    exact singleton_subset_iff.mpr (Prefix.mem_heights.mpr ⟨r,rfl⟩)
  | succ d ih =>
    let hb' : 0 < 3*b := by omega
    let B := Grid.build R d (3*b) hb'
    have pos : 0 < Fintype.card B.P.Last := by
      rw [show Fintype.card B.P.Last = Fintype.card R * 3^d from (Grid.specification R d hb').terminals]
      exact Nat.mul_pos (Fintype.card_pos_iff.mpr ⟨r⟩) (by positivity)
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp pos
    change (B.P.extend hb).heights = _
    rw [Grid.grow_all B.P hb j, show B.P.heights = levels d (3*b) from ih hb',levels]

private theorem highest {I : Type} [Fintype I] {S : Prefix I} {w : ℕ}
    (h : S.heightBound w ∧ ∃ j, S.height j = w) :
    IsGreatest (S.heights : Set ℕ) w := by
  refine ⟨Prefix.mem_heights.mpr h.2,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
  exact h.1 i

variable {M V : ℕ} (F : Formula M V) (hM : 0 < M)

theorem small_heights :
    (smallOutput F hM).heights = smallSet (side M) := by
  let s := scale hM
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  change (s.small v W).heights = _
  rw [Grid.Scale.small,Grid.heights,Grid.middle,Prefix.splice_heights,
    levels_eq (Grid.corner s.pos),Grid.Scale.smallTests,GridFour.heights]
  rfl

theorem large_heights :
    (largeOutput F hM).heights = largeSet (side M) (bits M) := by
  let s := scale hM
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  change (s.large v W).heights = _
  rw [Grid.Scale.large,Grid.heights,Grid.middle,Prefix.splice_heights,
    levels_eq (Grid.corner s.pos),s.large_tests_heights]
  rfl

include F hM in
theorem small_palette : smallPalette (smallSet (side M)) := by
  let s := scale hM
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  refine ⟨side M,s.low,rfl,?_,?_⟩
  · rw [← small_heights F hM]
    exact s.small_distinct v W
  · rw [← small_heights F hM]
    exact highest (s.small_max v W)

include F hM in
theorem large_palette : largePalette (largeSet (side M) (bits M)) := by
  let s := scale hM
  let v := Triples.values (extra M) F
  let W := witnesses (extra M) F
  refine ⟨side M,bits M,s.low,?_,rfl,?_,?_⟩
  · rw [bits,rows_eq]
  · rw [← large_heights F hM]
    exact s.large_distinct v W
  · rw [← large_heights F hM]
    exact highest (s.large_max v W)

end DSA.Hardness.Wire.GridProgram
