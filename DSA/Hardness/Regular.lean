/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Framed

@[expose] public section

/-!
# From a placement to the regular rooms

Build each checkpoint from the live jobs in the strip. A single
assignment witnesses regularity at all slots, including the times
strictly between consecutive checkpoints.
-/

namespace DSA.Hardness.Prefix.Framed
open Finset

variable {I : Type} [Fintype I] {S : Prefix I} {m D U k L q : ℕ}
    {s : Spacing.Line ((2*m-1)*(4*U)+D) (4*U)} {A : Finset ℕ} {y : I → ℕ}
    (h : S.Framed m D (4*U) s A y) (c : S.Checks m U k)

noncomputable def slots : Decode.Slots m (m-A.card) D U k ↥A where
  rooms := by rw [Fintype.card_coe]; exact h.size
  initial t p := ∑ i ∈ within (S.input.live (c.first t)) y (4*U) p, S.height i
  init_fit t := h.inner (c.first t)
  init_outside t := ∑ i ∈ beyond (S.input.live (c.first t)) y (4*U) A, S.height i
  init_out_fit t := by
    rw [Nat.mul_comm 4 (m-A.card),Nat.mul_assoc]
    exact h.outer (c.first t)
  init_active t := (h.gaps.partition_sum _ y S.height).trans (c.full t)
  inside t p := packet (within (S.input.live (c.later t)) y (4*U) p) S.height
    (fun i _ => c.lower i)
  outside t := packet (beyond (S.input.live (c.later t)) y (4*U) A) S.height
    (fun i _ => c.lower i)
  in_fit t p := by
    rw [packet_load]
    exact h.inner _ p
  out_fit t := by
    rw [packet_load, Nat.mul_comm 4 (m-A.card),Nat.mul_assoc]
    exact h.outer _
  active t := (h.gaps.partition_card _ y).trans (c.count t)

theorem assigned (hu : 6 ≤ U) : c.Regular
    (fun p : ↥(h.slots c).regular => within univ y (4*U) p.val) := by
  have he (t : ℕ) (p : ↥A) :
      S.present (within univ y (4*U) p) t = within (S.input.live t) y (4*U) p := by
    ext i
    simp [within]
  constructor
  · intro r p hn
    refine disjoint_left.mpr ?_
    intro i hi hj
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    rcases h.gaps.apart _ r.val.property _ p.val.property
      (fun e => hn (Subtype.ext (Subtype.ext e))) with ha | ha <;> omega
  · intro p t
    rw [he]
    exact h.inner _ _
  · intro p t
    rw [he]
    exact (((h.slots c).mem_regular hu p.val).mp p.property).1 t
  · intro p t
    rw [he]
    exact (((h.slots c).mem_regular hu p.val).mp p.property).2 t

include h in
/-- All four initial and all later checkpoint counts are consequences
of the placement and the test schedule. -/
theorem matching {v : Fin 3 → Fin m → Fin q} (read : c.Reads v)
    (hL : 0 < L) (hk : k ≤ 64*L) (hU : U = 210*L) (hR : m ≤ A.card + 2*D) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ q ≤ M.card + 9*D := by
  obtain ⟨_,M,hi,hs⟩ := read _ (h.assigned c (by omega))
  rw [Fintype.card_coe] at hs
  have := (h.slots c).regular_count hL hk hU (by omega)
  exact ⟨M,hi,by omega⟩

end DSA.Hardness.Prefix.Framed
