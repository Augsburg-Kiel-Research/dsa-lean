/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMTask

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

def scaleCost (W M x : ℕ) := traffic W x * ((M+1)*(M+1))

theorem traffic_scale (W M x : ℕ) : traffic W x ≤ scaleCost W M x :=
  Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem panel_scale (W M x : ℕ) : panelCost W M ≤ scaleCost W M x := by
  unfold panelCost scaleCost traffic
  rw [mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos x))

theorem scale_len (W M x : ℕ) : x+1 ≤ scaleCost W M x :=
  (traffic_len W x).trans (traffic_scale W M x)

theorem scale_old (W M x : ℕ) : M+1 ≤ scaleCost W M x :=
  ((traffic_len W M).trans (panel_len W M)).trans (panel_scale W M x)

theorem scale_regions {z : ℕ} (W x : ℕ) (hz : z ≤ 1+2*M) :
    13 + regionsCost W x z ≤ 3000 * scaleCost W M x := by
  have hp := traffic_len W x
  have ht := Nat.le_mul_of_pos_right (traffic W x) (Nat.succ_pos M)
  have he := Nat.mul_le_mul hz (show 1200*traffic W x + 1 ≤ 1201*traffic W x by omega)
  unfold regionsCost scaleCost
  linarith [Nat.zero_le (traffic W x*M),Nat.zero_le (traffic W x*M*M)]

theorem scale_prepare (h : Recover.Ranked X l r) (hy : ys.length ≤ M) :
    cost X l r W xs ys ≤ 1100*scaleCost W M xs.length := by
  apply (cost_bound h W xs ys).trans
  unfold scaleCost traffic
  rw [mul_assoc 1100,mul_assoc 1100]
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (by rw [pow_two];exact Nat.mul_le_mul (by omega) (by omega)))

theorem scale_paint (W : ℕ) (h : Scope W n b s M (d+1) a X T') :
    400*panelCost W (T'.old.length+(T'.node X b s).group.residual.length) ≤
      400*scaleCost W M T'.jobs.length := by
  apply Nat.mul_le_mul_left
  apply le_trans _ (panel_scale _ _ _)
  apply panel_le
  rw [← Scope.next_size]
  have := h.next_limit
  omega

theorem touched_zone (i : ℕ) (hi : touched i) : zone 142 153 i := by
  unfold touched assemblyVars uniqueVars changes dest zone at *
  omega

end DSA.RAM.UnitHeap
