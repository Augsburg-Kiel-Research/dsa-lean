/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Checkpoints
public import DSA.Hardness.RoomFit
public import DSA.Hardness.RoomPart

@[expose] public section

/-!
# Accounting for all suffix requests

The separating requests remain present at every suffix slot. A job's
bottom address fixes its room for its entire lifetime. The other jobs
use only cells outside both the selected rooms and the separators.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {I : Type} (S : Prefix I)

structure Framed (m D w : ℕ) (s : Spacing.Line ((2*m-1)*w+D) w) (A : Finset ℕ)
    (y : I → ℕ) : Prop where
  positive : 0 < m
  blue : s.blue.card = m-1
  gaps : Gaps ((2*m-1)*w+D) w s.blue A
  packed : S.Packed y ((2*m-1)*w+D)
  clear : ∀ i, ∀ b ∈ s.blue, Spacing.Separate (y i) (S.height i) b w

namespace Framed
variable {S} {m D w : ℕ} {s : Spacing.Line ((2*m-1)*w+D) w} {A : Finset ℕ} {y : I → ℕ}
    (h : S.Framed m D w s A y)
include h

theorem size : A.card + (m-A.card) = m := by
  have := h.gaps.card_le
  have := h.blue
  have := h.positive
  omega

variable [Fintype I]

private theorem disjoint_at {t : ℕ} {e : Finset I} (he : e ⊆ S.input.live t)
    (i : I) (hi : i ∈ e) (j : I) (hj : j ∈ e) (hne : i ≠ j) :
    y i + S.height i ≤ y j ∨ y j + S.height j ≤ y i :=
  h.packed.apart ((S.active_iff i t).mp (S.input.mem_live.mp (he hi)))
    ((S.active_iff j t).mp (S.input.mem_live.mp (he hj))) hne

theorem inner (t : ℕ) (p : ↥A) :
    (∑ i ∈ within (S.input.live t) y w p, S.height i) ≤ w := by
  apply h.gaps.room_fit _ y _ (fun i _ => h.packed.top_nat i) (fun i _ => h.clear i)
    (h.disjoint_at (t := t) (filter_subset _ _)) p.property
  exact fun _ hi => (mem_filter.mp hi).2

theorem outer (t : ℕ) :
    (∑ i ∈ beyond (S.input.live t) y w A, S.height i) ≤ (m-A.card)*w+D := by
  have v := h.gaps.outside_fit (beyond (S.input.live t) y w A) y S.height
    (fun i _ => h.packed.top_nat i) (fun i _ => h.clear i)
    (h.disjoint_at (t := t) (filter_subset _ _))
    (fun b hb => s.top b (mem_union_right _ hb))
    (fun b hb c hc => s.apart b (mem_union_right _ hb) c (mem_union_right _ hc))
    (fun _ hi => (mem_filter.mp hi).2)
  have := h.size
  have := h.positive
  have := h.blue
  have eq : 2*m-1 = (s.blue.card + A.card) + (m-A.card) := by omega
  have hsum := congrArg (· * w) eq
  simp only [Nat.add_mul (s.blue.card+A.card)] at hsum
  omega

end Framed
end DSA.Hardness.Prefix
