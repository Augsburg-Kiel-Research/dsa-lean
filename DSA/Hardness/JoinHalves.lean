/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.JoinOperation
public import DSA.Hardness.TwoQueue

@[expose] public section

/-!
# Rejoining a subset of the queues

Each selected label has one splitting level. Among labels still
split we restore one with shortest halves. Its pairs are shortest
even among all requests, since a restored height is at least three
and every half has height at most two.
-/

namespace DSA.Hardness.Joining
open Join Join.Copies Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

structure Halves (X : Instance ι) (tag : ι → κ) (init : κ → ℕ) : Prop where
  compatible : Queue.Compatible X tag
  minimum : ∀ i, 3 ≤ X.height i
  short : ∀ i, 0 < init (tag i) → X.height i ≤ 4
  binary : ∀ a, init a ≤ 1
  used : ∀ a, 0 < init a → ∃ i, tag i = a
  total : ∑ a, init a ≤ 8

end DSA.Hardness.Joining
