/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridFourLevels
public import DSA.Hardness.GridTimePeak

@[expose] public section

/-!
# Exact number of heights at the constant grid scale

The two suffix heights lie below the smallest division height 36.
The wall height misses the multiples of twelve, and the tallest
initial block exceeds every division height. The third array height
already occurs at the root of the tree.
-/

namespace DSA.Hardness.Grid
open Finset

variable {u a d : ℕ} {I : Type} [Fintype I] {S : Prefix I}

theorem distinct_at_scale (hu : 0 < u) (ha : 0 < a) (he : a = 42*3^d)
    (hs : S.heights = {18,24})
    (P : Middle u a (middle (Block u) d 12 (by decide) S)) :
    (tape hu ha P).heights.card = 5*d+5 := by
  let U := build (Block u) d 12 (by decide)
  have old : U.P.heights.card = 5*d+1 :=
    build_distinct_exact (Block u) (corner hu) d (by decide)
  have min (x : ℕ) (hx : x ∈ U.P.heights) : 36 ≤ x := by
    obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
    exact build_min (Block u) d (b := 12) (by decide) i
  have max (x : ℕ) (hx : x ∈ U.P.heights) : x ≤ 2*a := by
    obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
    have h : U.P.height i ≤ 7*12*3^d := (specification (Block u) d (b := 12) (by decide)).max i
    rw [he]
    omega
  have big : 42 ≤ a := by
    rw [he]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have odd : 3^d % 2 = 1 := by
    clear * - d
    induction d with
    | zero => rfl
    | succ d ih => rw [pow_succ]; omega
  have miss : a ∉ U.P.heights := by
    intro hx
    obtain ⟨i,hi⟩ := Prefix.mem_heights.mp hx
    obtain ⟨k,_,hk⟩ := build_multiple (Block u) d (b := 12) (by decide) i
    have h := hi.symm.trans hk
    omega
  have diss : Disjoint U.P.heights ({18,24} : Finset ℕ) := by
    apply disjoint_left.mpr
    intro x hx hh
    have := min x hx
    rw [mem_insert, mem_singleton] at hh
    omega
  have large : 4*a ∉ U.P.heights ∪ ({18,24} : Finset ℕ) := by
    intro hx
    rcases mem_union.mp hx with hx | hx
    · have := max _ hx
      omega
    · rw [mem_insert,mem_singleton] at hx
      omega
  have wall : a ∉ insert (4*a) (U.P.heights ∪ ({18,24} : Finset ℕ)) := by
    rw [mem_insert,mem_union,mem_insert,mem_singleton]
    rintro (eq | hx | eq | eq)
    · omega
    · exact miss hx
    · omega
    · omega
  rw [heights, middle, Prefix.splice_heights, hs]
  change (insert a (insert (4*a) (U.P.heights ∪ ({18,24} : Finset ℕ)))).card = _
  rw [card_insert_of_notMem wall,card_insert_of_notMem large,card_union_of_disjoint diss,
    old,show ({18,24} : Finset ℕ).card = 2 by decide]

end DSA.Hardness.Grid
