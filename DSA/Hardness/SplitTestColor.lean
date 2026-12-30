/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.SplitTestParts
public import DSA.BoxGreedy
public import DSA.Coloring

@[expose] public section

/-!
## Greedy placement of the split suffix

The existing interval coloring algorithm assigns a fixed color to each
unit, processing arrivals in order. Interpreting a color as a room and
an offset gives the local placement used by the alternating prefix.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {I : Type} [Fintype I] (S : Prefix I) {m w c : ℕ}

/-- An executable placement given any enumeration covering the labels. -/
def unitLayout [DecidableEq I] (xs : List I) (all : ∀ i, i ∈ xs)
    (hw : 0 < w) (unit : ∀ i, S.height i = 1)
    (peak : S.input.peak ≤ ((m*w : ℕ) : ℚ)) : S.Layout m w := by
  let color := Box.Algorithm.color S.input ∅ xs
  have full : xs.toFinset = univ := by ext i; simp [all i]
  have ok : Box.Algorithm.Proper S.input ∅ (m*w) univ color := by
    rw [← full]
    apply Box.Algorithm.color_spec
    rw [full]
    exact S.input.card_live_le (fun i => by rw [S.integral, unit, Nat.cast_one]) peak
  have bound (i : I) : color i < m*w := by simpa using ok.bound i (mem_univ i)
  refine {
    room := fun i => ⟨color i / w, (Nat.div_lt_iff_lt_mul hw).mpr (bound i)⟩
    offset := fun i => color i % w
    inside := ?_
    apart := ?_ }
  · intro i
    rw [unit]
    exact Nat.mod_lt _ hw
  · intro i j ne meet same
    have h : color i / w = color j / w := congrArg Fin.val same
    have diff : color i % w ≠ color j % w := by
      intro he
      apply ok.sep i (mem_univ i) j (mem_univ j) ne meet
      calc
        color i = color i % w + w * (color i / w) := (Nat.mod_add_div _ _).symm
        _ = color j := by rw [h, he, Nat.mod_add_div]
    unfold Spacing.Separate
    rw [unit, unit]
    omega

/-- All suffix requests are short enough to be split, so only the total
number of live cells matters. No matching or routing plan is required. -/
def splitLayout [DecidableEq I] (xs : List (S.Parts c)) (all : ∀ i, i ∈ xs)
    (hw : 0 < w) (short : ∀ i, S.height i ≤ c)
    (peak : S.input.peak ≤ ((m*w : ℕ) : ℚ)) : (S.splitAt c).Layout m w :=
  (S.splitAt c).unitLayout xs all hw (fun i => ite_eq_left (short i.1))
    (by rw [S.split_peak]; exact peak)

theorem split_layout (hw : 0 < w) (short : ∀ i, S.height i ≤ c)
    (peak : S.input.peak ≤ ((m*w : ℕ) : ℚ)) :
    Nonempty ((S.splitAt c).Layout m w) := by
  classical
  exact ⟨S.splitLayout univ.toList (by simp) hw short peak⟩

end DSA.Hardness.Prefix
