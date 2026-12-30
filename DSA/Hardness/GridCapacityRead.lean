/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridCapacity
public import DSA.Hardness.TestRead

@[expose] public section

/-!
## Decoding the matching in a family of selected rooms

The slot counts include both the unselected rooms and the additional
available height. This gives bounds for both logarithmically growing
and constant test heights.
-/

namespace DSA.Hardness.Grid.Capacity
open Finset Prefix Tests
variable {m D U k L q : ℕ} {A : Finset ℕ} {v W : Fin 3 → Fin m → Fin q}

section Checks
variable {I : Type} [Fintype I] {S : Prefix I} {y : I → ℕ}
    (h : Capacity S y A m D (4*U)) (c : S.Checks m U k)

noncomputable def slots : Decode.Slots m (m-A.card) D U k ↥A where
  rooms := by rw [Fintype.card_coe]; exact Nat.add_sub_of_le h.size
  initial t r := ∑ i ∈ within (S.input.live (c.first t)) y (4*U) r, S.height i
  init_fit t := h.inner (c.first t)
  init_outside t := ∑ i ∈ beyond (S.input.live (c.first t)) y (4*U) A, S.height i
  init_out_fit t := by
    rw [Nat.mul_comm 4 (m-A.card),Nat.mul_assoc]
    exact h.outer (c.first t)
  init_active t := (h.partition_sum _ S.height).trans (c.full t)
  inside t r := packet (within (S.input.live (c.later t)) y (4*U) r) S.height
    (fun i _ => c.lower i)
  outside t := packet (beyond (S.input.live (c.later t)) y (4*U) A) S.height
    (fun i _ => c.lower i)
  in_fit t r := by
    rw [packet_load]
    exact h.inner _ r
  out_fit t := by
    rw [packet_load, Nat.mul_comm 4 (m-A.card),Nat.mul_assoc]
    exact h.outer _
  active t := (h.partition_card _).trans (c.count t)

theorem assigned (hu : 6 ≤ U) : c.Regular
    (fun r : ↥(h.slots c).regular => within univ y (4*U) r.val) := by
  constructor
  · intro r p hn
    exact h.disjoint r.val p.val (fun e => hn (Subtype.ext e))
  · intro r t
    rw [Capacity.present]
    exact h.inner _ _
  · intro r t
    rw [Capacity.present]
    exact (((h.slots c).mem_regular hu r.val).mp r.property).1 t
  · intro r t
    rw [Capacity.present]
    exact (((h.slots c).mem_regular hu r.val).mp r.property).2 t

include h in
theorem matching (hu : 6 ≤ U) (read : c.Reads v) :
    ∃ (M : Finset (Fin m)) (e : ℕ), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + (m-A.card) + 4*D + e ∧ e*(U-1) ≤ k*(4*(m-A.card)+D) := by
  obtain ⟨_,M,hi,hs⟩ := read _ (h.assigned c hu)
  rw [Fintype.card_coe] at hs
  have := (h.slots c).count
  exact ⟨M,_,hi,by omega,(h.slots c).total_missing hu⟩

end Checks

variable {hm : 0 < m}

theorem program_loss {hu : 6 ≤ U}
    {y : (compile (program v W L) q U hm hu).Job → ℕ}
    (h : Capacity (compile (program v W L) q U hm hu).tape y A m D (4*U))
    (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W) :
    ∃ (M : Finset (Fin m)) (e : ℕ), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + (m-A.card) + 4*D + e ∧ e*(U-1) ≤ (56*L+8)*(4*(m-A.card)+D) := by
  have hs := h.matching _ hu (program_reads hq hL hw hm hu)
  rw [program_later] at hs
  exact hs

theorem program_matching {hu : 6 ≤ 210*L}
    {y : (compile (program v W L) q (210*L) hm hu).Job → ℕ}
    (h : Capacity (compile (program v W L) q (210*L) hm hu).tape y A m D (4*(210*L)))
    (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W) (hl : 0 < L) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + 3*(m-A.card) + 5*D := by
  obtain ⟨M,e,hi,size,late⟩ := h.program_loss hq hL hw
  have small : e ≤ 2*(m-A.card)+D := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 209) hl)
    calc
      _ ≤ e*(210*L-1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := late
      _ ≤ 64*L*(4*(m-A.card)+D) := Nat.mul_le_mul_right _ (by omega)
      _ = 256*(L*(m-A.card)) + 64*(L*D) := by ring
      _ ≤ 418*(L*(m-A.card)) + 209*(L*D) := by omega
      _ = _ := by ring
  exact ⟨M,hi,by omega⟩

theorem program_six
    {y : (compile (program v W L) q 6 hm le_rfl).Job → ℕ}
    (h : Capacity (compile (program v W L) q 6 hm le_rfl).tape y A m D (4*6))
    (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W) (hl : 0 < L) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + 53*L*(m-A.card) + 17*L*D := by
  obtain ⟨M,e,hi,size,late⟩ := h.program_loss hq hL hw
  have small : e*5 ≤ 256*(L*(m-A.card)) + 64*(L*D) := by
    refine late.trans ((Nat.mul_le_mul_right _ (show 56*L+8 ≤ 64*L by omega)).trans_eq ?_)
    ring
  have := Nat.le_mul_of_pos_left (m-A.card) hl
  have := Nat.le_mul_of_pos_left D hl
  refine ⟨M,hi,?_⟩
  rw [Nat.mul_assoc 53,Nat.mul_assoc 17]
  omega

end DSA.Hardness.Grid.Capacity
