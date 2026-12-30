/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupAdmissible
public import DSA.GroupCohortRAMAux

@[expose] public section

namespace DSA.RAM.Peak.Pipeline
set_option exponentiation.threshold 1024
open Exact Grouping Grouping.Frames
open scoped DSA.RAM.Block
variable {n d B k u x y r : ℕ} {m t : Mem} {X : Instance (Fin n)} {c : Cmd}


/-- The scan over components and the traversal use the same job bound.
All dyadic precision and recursion-depth terms are logarithmic in B. -/
theorem sum_bound {v q w : ℕ} (h₁ : x ≤ 10000*(r+1)*(n+1)*(w+1)^2)
    (h₂ : y ≤ (u+100)*(k+1)*(v+1)) (h₃ : u ≤ 3000 + (q+w+2)^256)
    (hk : k ≤ n) (hv : v ≤ w) :
    x + y + 100*(n+1) ≤ (n+1)*(w+q+r+2)^300 := by
  let L := w+q+r+2
  have hp : 2 ≤ L := by unfold L;omega
  have hw : w+1 ≤ L := by unfold L;omega
  have hr : r+1 ≤ L := by unfold L;omega
  have hh : q+w+2 ≤ L := by unfold L;omega
  have ha : x ≤ (n+1)*(10000*L^3) := by
    refine h₁.trans ?_
    rw [show (n+1)*(10000*L^3) = 10000*L*(n+1)*L^2 by ring]
    gcongr
  have hb : y ≤ (n+1)*((3100+L^256)*L) := by
    have hu : u+100 ≤ 3100 + L^256 := by
      have := Nat.pow_le_pow_left hh 256
      omega
    refine h₂.trans ?_
    rw [← mul_assoc,mul_comm (n+1)]
    gcongr
    omega
  have he (i : ℕ) (hi : i ≤ 257) : L^i ≤ L^257 := Nat.pow_le_pow_right (by omega) hi
  have h₀ : 10000*L^3 + (3100+L^256)*L + 100 ≤ L^300 := by
    have hc : 20000 ≤ L^43 := (by decide : 20000 ≤ 2^43).trans (Nat.pow_le_pow_left hp _)
    have hd := Nat.mul_le_mul_right (L^257) hc
    rw [← pow_add,show 43+257 = (300:ℕ) from rfl] at hd
    have := he 3 (by decide)
    have := Nat.le_self_pow (by decide : 257 ≠ 0) L
    rw [Nat.add_mul,← pow_succ,show 256+1 = (257:ℕ) from rfl]
    omega
  have ht := Nat.mul_le_mul_left (n+1) h₀
  rw [Nat.mul_add,Nat.mul_add,mul_comm (n+1) 100] at ht
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add ha hb) _) ht

theorem cost_bound [Nonempty (Fin n)] {hd : 0 < d} {h : Init.Space n d B}
    {F : Roster (Init.config X hd h)} (hs : Staged F m) (hb : B = Init.bound n d)
    (hx : x ≤ 100*(n+1)) :
    let D := F.data (m 5) hs.space
    Init.cost n d + (stageTime (Init.config X hd h) +
        AuxCatalogue.cost D.xs.length D.R D.h (Bridge.charge D (Init.q d))) + x ≤ ticks n d := by
  let D := F.data (m 5) hs.space
  have hv := Nat.size_le_size D.bound
  have hu := Bridge.upper (suitable hs hb).toRoom
  have ht := sum_bound (Init.stage_bound X hd h)
    (AuxCatalogue.cost_bound D.xs.length D.R D.h (Bridge.charge D (Init.q d))) hu
    (show D.xs.length ≤ n from D.len) hv
  unfold ticks
  rw [← hb]
  dsimp only
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_left hx _).trans ht) _

end DSA.RAM.Peak.Pipeline
