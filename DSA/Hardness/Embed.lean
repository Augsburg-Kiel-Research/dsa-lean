/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Blue
public import DSA.Hardness.Splice

@[expose] public section

/-!
## Placing the suffix in the released red blocks

A suffix layout uses the same room and the same offset for the whole
lifetime of each request. Place room r at address 2rw. The surviving
blue jobs are in odd blocks and cannot meet any of these intervals.
-/

namespace DSA.Hardness.Prefix
open Spacing

/-- A placement in m separate rooms of width w. -/
structure Layout {I : Type} (S : Prefix I) (m w : ℕ) where
  room : I → Fin m
  offset : I → ℕ
  inside : ∀ i, offset i + S.height i ≤ w
  apart : ∀ i j, i ≠ j → S.input.Meet i j → room i = room j →
    Separate (offset i) (S.height i) (offset j) (S.height j)

namespace Layout
variable {J I : Type} {P : Prefix J} {S : Prefix I} {m w : ℕ} (L : S.Layout m w)

/-- The absolute address computed from the local placement. -/
def bottom (i : I) := 2*(L.room i).val*w + L.offset i

theorem block (i : I) :
    2*(L.room i).val*w ≤ L.bottom i ∧
    L.bottom i + S.height i ≤ (2*(L.room i).val+1)*w := by
  rw [Nat.succ_mul (2*(L.room i).val) w]
  unfold bottom
  have := L.inside i
  omega

theorem top (i : I) : L.bottom i + S.height i ≤ (2*m-1)*w := by
  have := (L.room i).isLt
  exact (L.block i).2.trans (Nat.mul_le_mul_right w (by omega))

theorem below {i j : I} (h : L.room i < L.room j) : L.bottom i + S.height i ≤ L.bottom j := by
  exact (L.block i).2.trans ((Nat.mul_le_mul_right w (by omega :
    2*(L.room i).val+1 ≤ 2*(L.room j).val)).trans (L.block j).1)

theorem separate (i j : I) (hne : i ≠ j) (hm : S.input.Meet i j) :
    Separate (L.bottom i) (S.height i) (L.bottom j) (S.height j) := by
  rcases lt_trichotomy (L.room i) (L.room j) with h | h | h
  · exact .inl (L.below h)
  · have := L.apart i j hne hm h
    unfold Separate at *
    unfold bottom
    rw [h]
    omega
  · exact .inr (L.below h)

theorem packed : S.Packed L.bottom ((2*m-1)*w) := by
  refine ⟨Nat.cast_nonneg _, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro i
    rw [S.integral i, Rat.cast_natCast]
    exact_mod_cast L.top i
  · intro i j hne hm
    rw [S.integral i, S.integral j, Rat.cast_natCast, Rat.cast_natCast]
    have h := L.separate i j hne hm
    unfold Separate at h
    exact_mod_cast h

/-- No suffix job occupies any part of an odd block. -/
theorem avoids_odd (i : I) {n : ℕ} (hn : n%2 ≠ 0) :
    Separate (L.bottom i) (S.height i) (n*w) w := by
  by_cases he : 2*(L.room i).val < n
  · exact .inl ((L.block i).2.trans (Nat.mul_le_mul_right w he))
  · right
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right w (by omega : n+1 ≤ 2*(L.room i).val)).trans (L.block i).1

/-- Any prefix whose terminal colors follow the grid can be joined to
the layout at the same capacity. The witness is explicit and retains all
prefix addresses. -/
theorem embed_grid [Fintype J] {y : J → ℕ} (hu : P.Uniform w) (hg : P.Grid w y)
    (hp : P.Packed y ((2*m-1)*w)) :
    (P.splice S).Packed (Sum.elim y L.bottom) ((2*m-1)*w) := by
  refine (P.splice_packed_iff S hu).mpr ⟨hp, L.packed, ?_⟩
  intro i b hb
  change b ∈ P.side y false at hb
  obtain ⟨j,hj,rfl⟩ := P.mem_side.mp hb
  obtain ⟨n,he,hr⟩ := hg j
  rw [he]
  exact L.avoids_odd i (fun hn => Bool.false_ne_true (hj.symm.trans (hr.mpr hn)))

end Layout

/-- The concrete timed prefix admits every suffix with a layout in its
m released rooms. -/
theorem embed {h d a m : ℕ} (ha : 0 < a) (hm : 2*m-1 = length h d)
    {I : Type} {S : Prefix I} (L : S.Layout m (7*a)) :
    let b := build h d a ha
    ∃ y, (b.P.splice S).Packed y (capacity h d a) := by
  intro b
  have hs : Spec h d a b := specification _ _ _
  have hp : b.P.Packed b.y (capacity h d a) := hs.fits
  rw [capacity, ← hm] at hp ⊢
  exact ⟨_, L.embed_grid hs.uniform hs.grid hp⟩

end DSA.Hardness.Prefix
