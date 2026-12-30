/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMCapacity

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}
variable {T' : Task}

open Box.Algorithm (Works empty sibling combineRows)
variable {F : Task}

open Box.Fast (width rowCount Located groups LocatedCorrect)


def rowPrice (W b s : ℕ) := 4096*(W.size+2)*(b*s*s)^4
def unitTotal (W b s x : ℕ) := 1 + (solveCost W b s x + fillCost W b s x)
def envelope (W b s x : ℕ) := (x.size+1)*traffic W x*(rowPrice W b s)^2

theorem row_price (hb : 0 < b) (hs : 0 < s) (hx : x ≤ W) :
    rowCount b s x + 1 ≤ rowPrice W b s := by
  let z := b*s*s
  have hp : 0 < z := Nat.mul_pos (Nat.mul_pos hb hs) hs
  have ht := Nat.mul_le_mul (Nat.size_le_size hx) (Box.Fast.capacity_bound hp)
  have he : z*z ≤ z^4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right hp (by decide)
  have hh := Nat.mul_le_mul_left 24 he
  have hh' := Box.budget_le hp
  have hv : 1 ≤ z^4 := Nat.pow_pos hp
  change x.size * capacity (budget z) + 3*budget z + 1 ≤ 4096*(W.size+2)*z^4
  linarith [Nat.zero_le (W.size*z^4)]

theorem cost_price (W : ℕ) : unitCost W ≤ 100*(W.size+2)^3 := by
  have hh : Strips.width W ≤ 2*(W.size+2) := by rw [Strips.width,nat_bits];omega
  have he : (3*Strips.width W).log2+1 ≤ 7*(W.size+2) := by
    have := Nat.log2_le_self (3*Strips.width W)
    omega
  apply (Nat.mul_le_mul hh (Nat.pow_le_pow_left he 2)).trans
  calc
    _ = 98*(W.size+2)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem total_envelope (hb : 0 < b) (hs : 0 < s) (hx : x ≤ W) :
    unitTotal W b s x ≤ 2^32 * envelope W b s x := by
  let P := rowPrice W b s
  let M := Box.Fast.width b s x
  let K := rowCount b s x
  let G := envelope W b s x
  have hp : K+1 ≤ P := row_price hb hs hx
  have hm : M+1 ≤ P := by unfold K rowCount at hp;unfold M;omega
  have hh' : 1 ≤ P := by omega
  have hh : P ≤ P^2 := Nat.le_self_pow (by decide) _
  have ha : traffic W x * (K+1) ≤ G :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (hp.trans hh)
  have hv : traffic W x ≤ G :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ha
  have ht := (traffic_len W x).trans hv
  have he : subtree W M x.size x ≤ 20000 * G := by
    have h₁ := Nat.mul_le_mul (Nat.le_succ x.size)
      (Nat.mul_le_mul_left (unitCost W) (Nat.le_succ x))
    have h₂ := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hm 2)
    apply le_trans _ (Nat.mul_le_mul_left 20000 h₂)
    unfold subtree walkRate
    exact le_of_eq (by ring)
  change 1 + ((70*traffic W x + (subtree W M x.size x + 1)) +
    (2 + 2^30 * traffic W x * (K+1) + 50*(x+1))) ≤ 2^32 * G
  rw [mul_assoc (2^30)]
  omega

theorem envelope_le (hb : 0 < b) (hs : 0 < s) (hx : x ≤ W) :
    2^32*envelope W b s x ≤ unitRate W b s * (x+1) := by
  have hh : x.size+1 ≤ W.size+2 := by have := Nat.size_le_size hx;omega
  have he := Nat.mul_le_mul hh (Nat.mul_le_mul_right (x+1) (cost_price W))
  apply (Nat.mul_le_mul_left (2^32) (Nat.mul_le_mul_right ((rowPrice W b s)^2) he)).trans
  calc
    _ = ((W.size+2)^6 * (2^32*100*4096^2) * b^8 * s^16)*(x+1) := by
      unfold rowPrice
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < W.size+2) (by decide : 6 ≤ 8))
        (by decide : 2^32*100*4096^2 ≤ (2:ℕ)^100))
      (Nat.pow_le_pow_right hb (by decide : 8 ≤ 10)))
      (Nat.pow_le_pow_right hs (by decide : 16 ≤ 20)))

theorem unit_total (hb : 0 < b) (hs : 0 < s) (hx : x ≤ W) :
    unitTotal W b s x ≤ unitRate W b s * (x+1) :=
  (total_envelope hb hs hx).trans (envelope_le hb hs hx)

end DSA.RAM.UnitHeap
