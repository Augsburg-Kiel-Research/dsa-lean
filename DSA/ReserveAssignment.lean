/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTolerances

/-!
# Cost of the gap transfers at the grid widths of the search

The fractions of a group are determined at its node. A path can continue
through any of its children. The charge per slot uses the corresponding
child's demands. A release ledger in a cell accounts for newly frozen
addresses which are free of home requests and large reservations.
-/

@[expose] public section

namespace DSA.Reserve

open Finset DSA.Parameters

variable {D S : ℕ} {X A T K : Type*}

theorem Chain.prefix_of_append [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype X] {e : K} {allowed : Fin D → X → Prop} {source : Fin D → K}
    {pre post : List (Step K X D)} (h : Chain allowed e source (pre ++ post)) :
    Chain allowed e source pre := by
  induction pre generalizing source with
  | nil => exact .nil _
  | cons s tail ih =>
    rw [List.cons_append] at h
    cases h with
    | cons h₁ h₂ => exact .cons h₁ (ih h₂)

theorem Grid.start_point (first : Fin D) (z : Fin (Draw.samples D)) (x : A) :
    (Grid.start first z x).point = .available first := by
  unfold Grid.start Status.point
  rw [dite_eq_left (show first.val ≤ (Draw.draw z first).val from Draw.eligible z first)]

namespace Scales

def allowed (S : ℕ) (index : X → ℕ) : Fin D → X → Prop :=
  eligible (fun u => w S u.val) (fun x => w S (index x))

def error (S : ℕ) : ℚ := (1 / (S : ℚ))^4

theorem limit_anti (hs : 0 < S) : Antitone (fun u : Fin D => w S u.val) :=
  fun _ _ h => w_anti hs h

theorem nested (hs : 0 < S) (index : X → ℕ) : Nested (D := D) (allowed S index) :=
  nested_of_antitone _ (limit_anti hs)

/-- For a used gap at candidate i the width estimate for label u follows
from the two earlier guards and the widths of its neighboring cells. -/
theorem size [LinearOrder A] (hs : 8 ≤ S)
    {mass : A → ℚ} (hw : ∀ a, 0 ≤ mass a) {u i : Fin D} (hu : u ≤ i)
    {gap left right env : Finset A} {earlier : A → Prop} {height : ℚ}
    (h : Demand.Guarded gap left right earlier)
    (hc : interval env) (ht : ∃ a ∈ env, a ∈ gap) (hd : ∀ a ∈ env, ¬ earlier a)
    (hh : height ≤ Demand.width mass env)
    (hg : Demand.width mass gap ≤ upper S i.val)
    (hl : Demand.width mass left ≤ w S (i.val+2))
    (hr : Demand.width mass right ≤ w S (i.val+2)) :
    height ≤ β S * w S u.val :=
  h.height hw hc ht hd hh hg hl hr (gap_limit hs i.val)
    (by unfold β; positivity) (w_anti (by omega) hu)

variable [Fintype A] [Fintype X] [Fintype T] [Nonempty T]
  {mass : A → ℚ} {a a' : A → Status D} {index : X → ℕ}
  {samples : List (Sample ℚ X T D × T)} {first : Fin D}

/-- Required inequalities for a fractional assignment at one slot. -/
def Assigned (first : Fin D) (samples : List (Sample ℚ X T D × T))
    (index : X → ℕ) (home : X → ℚ) : Prop :=
    (∀ pre post, samples.map (fun bt => bt.1.step) = pre ++ post →
      ∀ (u : Fin D) (height : ℚ), height ≤ β (base D) * w (base D) u.val →
        (∀ x, 0 ≤ fractions first (error (base D)) pre u x) ∧
        (∑ x, fractions first (error (base D)) pre u x) = 1 ∧
        (∀ x, 0 < fractions first (error (base D)) pre u (some x) →
          height ≤ β (base D) * w (base D) (index x))) ∧
    (∀ x, home x + Sample.allocated first (error (base D)) samples (some x) ≤
      w (base D) (index x)) ∧
    Sample.allocated first (error (base D)) samples none ≤
      2 / ((D : ℚ) + 1) + 3 * (stages D : ℚ) * (1 / (base D : ℚ))

/-- The group vectors, cell capacities including home occupancy and cost
of overflow are obtained together for an arbitrary slot. Each vector is a
function of the common prefix only. The input to `size` can depend on the
particular request using the vector. -/
theorem transfers (hd : 1024 ≤ D) (hf : first.val = 0)
    (hw : ∀ a, 0 ≤ mass a) (h₁ : ∑ a, mass a = 1)
    (hs : ∀ r, (a r).point = .available first) (hlen : samples.length ≤ stages D)
    (trace : Trace mass (allowed (base D) index) (error (base D)) a samples a')
    (free : X → A → Bool) (home : X → ℚ)
    (ledger : ∀ x, Release.Ledger mass (free x) x (allowed (base D) index)
      (error (base D)) a samples a')
    (hhome : ∀ x, home x + (∑ r, if free x r then mass r else 0) ≤ w (base D) (index x)) :
    Assigned first samples index home := by
  have hb := base_large hd
  have hb₀ : 0 < base D := by omega
  have he : 0 < error (base D) := by unfold error; positivity
  have hp : 1 ≤ stages D := Nat.pow_pos (by omega)
  have run := trace.from_start hw h₁ hs
  have hm := nested (D := D) hb₀ index
  refine ⟨?_,fun x => (ledger x).capacity hw h₁ hs he hm (hhome x),
    run.overflow hf ?_ hp hlen hm⟩
  · intro pre post h u height hh
    have chain := run.chain he.le
    rw [h] at chain
    exact valid_fractions (limit_anti hb₀) he chain.prefix_of_append u
      (by unfold β; positivity) hh
  · exact_mod_cast (show D + 2 ≤ base D by omega)

end Scales

end DSA.Reserve
