/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FrontTimeSize
public import DSA.Hardness.FrontTimeStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

/-!
# An encoded length bound valid throughout iteration
-/

namespace DSA.Hardness.Wire.Front
open Turing.MultiTapeTM

def budget (h d a n : ℕ) :=
  let t := 5*h+8*d
  2*t+1 + (2*a+1 + (n*(1+9*h)) * (2*(4*t+42*a+8)+1))

theorem length_bound (h d a i : ℕ) (hi : i ≤ d) :
    (tape (step^[i] (initial h a))).length ≤ budget h d a (8^d) := by
  let s := step^[i] (initial h a)
  let t := 5*h+8*d
  obtain ⟨eq,hb,hl,hc⟩ := stages h a i
  have ht : s.1 ≤ t := eq.trans_le (by unfold t; omega)
  have length : s.2.2.length ≤ 8^d*(1+9*h) :=
    hl.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
  have small (u) (hu : u ∈ s.2.2) : (encItem u).length ≤ 4*t+42*a+8 := by
    have hu' : Small s.1 a u := hc u hu
    unfold Small at hu'
    rw [length_encProd,length_encProd,length_encProd]
    simp only [encUnary_apply,List.length_replicate,encBool_apply,List.length_singleton]
    omega
  have hl := (length_encList_le encItem s.2.2 small).trans (Nat.mul_le_mul_right _ length)
  change (tape s).length ≤ 2*t+1 + (2*a+1 + 8^d*(1+9*h) * (2*(4*t+42*a+8)+1))
  rw [length_encProd,length_encProd]
  simp only [encUnary_apply,List.length_replicate]
  have hb' : s.2.1 ≤ a := hb
  omega

end DSA.Hardness.Wire.Front
