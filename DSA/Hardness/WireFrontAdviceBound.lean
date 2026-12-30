/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFrontAdviceStep
public import DSA.Hardness.FrontTimeSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

/-!
# Bounding the placement annotations

The unannotated list already bounds all job fields and their number.
Each round contributes at most fourteen original units to an address.
The bound also applies to inputs with zero unit.
-/

namespace DSA.Hardness.Wire.Front.Placed
open Turing.MultiTapeTM
open Spacing.Division (offset Kind)

private theorem small_offset (k : Kind) : offset k ≤ 14 := by
  cases k <;> decide

private theorem addresses (h a i : ℕ) :
    ∀ v ∈ (step^[i] (initial h a)).2.2, v.2 ≤ (14*h+14+14*i)*a := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply,initial,Nat.mul_zero,Nat.add_zero]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · obtain rfl := List.mem_singleton.mp hv
      exact Nat.mul_le_mul_right _ (Nat.zero_le _)
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      have := List.mem_range.mp hj
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨⟨j,k⟩,hp,rfl⟩ := List.mem_map.mp hv
    have := List.mem_range.mp (List.mem_product.mp hp).1
    have := small_offset k
    exact Nat.mul_le_mul_right _ (by dsimp; omega)
  | succ i ih =>
    let s := step^[i] (initial h a)
    have unit : s.2.1 / 3 ≤ a := by
      have hu := (stages h a i).2.1
      rw [← erase_stages] at hu
      exact (Nat.div_le_self _ _).trans hu
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    rw [show 14*h+14+14*(i+1) = (14*h+14+14*i)+14 by omega,Nat.add_mul]
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
      exact (ih u hu).trans (Nat.le_add_right _ _)
    obtain ⟨⟨u,k⟩,hp,rfl⟩ := List.mem_map.mp hv
    have hu := (List.mem_filter.mp (List.mem_product.mp hp).1).1
    exact Nat.add_le_add (ih u hu) (Nat.mul_le_mul (small_offset k.val) unit)

def budget (h d a n : ℕ) :=
  let t := 5*h+8*d
  let addr := (14*h+14+14*d)*a
  2*t+1 + (2*a+1 + (n*(1+9*h)) * (2*(2*(4*t+42*a+8)+1+addr)+1))

theorem length_bound (h d a i : ℕ) (hi : i ≤ d) :
    (tape (step^[i] (initial h a))).length ≤ budget h d a (8^d) := by
  let s := step^[i] (initial h a)
  let t := 5*h+8*d
  let addr := (14*h+14+14*d)*a
  have hs := stages h a i
  rw [← erase_stages] at hs
  obtain ⟨eq,hb,hl,hc⟩ := hs
  have ht : s.1 ≤ t := eq.trans_le (by unfold t; omega)
  have length : s.2.2.length ≤ 8^d*(1+9*h) := by
    change (s.2.2.map Prod.fst).length ≤ _ at hl
    rw [List.length_map] at hl
    exact hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  have small (v) (hv : v ∈ s.2.2) : (encRow v).length ≤ 2*(4*t+42*a+8)+1+addr := by
    have hu : Small s.1 a v.1 := hc _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    have hy : v.2 ≤ addr := (addresses h a i v hv).trans (Nat.mul_le_mul_right _ (by omega))
    unfold Small at hu
    rw [length_encProd,length_encProd,length_encProd,length_encProd]
    simp only [encUnary_apply,List.length_replicate,encBool_apply,List.length_singleton]
    omega
  have bound := (length_encList_le encRow s.2.2 small).trans (Nat.mul_le_mul_right _ length)
  change (tape s).length ≤ 2*t+1 + (2*a+1 + 8^d*(1+9*h) * (2*(2*(4*t+42*a+8)+1+addr)+1))
  rw [length_encProd,length_encProd]
  simp only [encUnary_apply,List.length_replicate]
  have hb' : s.2.1 ≤ a := hb
  omega

end DSA.Hardness.Wire.Front.Placed
