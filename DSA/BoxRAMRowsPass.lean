/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMPaint

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box.Algorithm (extend)
variable {f' : ℕ → ℕ}

def paint :=
  blocked ▷ backSort 163 165 ▷ reverseVec 165 166 ▷ paintJobs

def panelCost (W x : ℕ) := traffic W x * (x+1)

theorem panel_le (hi : i ≤ j) : panelCost W i ≤ panelCost W j :=
  Nat.mul_le_mul (traffic_le hi) (Nat.succ_le_succ hi)

theorem panel_len (W n : ℕ) : traffic W n ≤ panelCost W n :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem paint_spec (h : Input B W n X l r m)
    (hy : Vector m 141 ys) (hf : Vector m 142 (flags l r xs ys))
    (hr : Vector m 139 (ys.map f')) (hz : Vector m 163 zs)
    (hl : Labels n zs) (hd : zs.Nodup) (hv : ∀ i ∈ ys, f' i ≤ W)
    (ha : 2+ys.length+2*zs.length ≤ W) (I : Words) :
    Produces B I paint m (400 * panelCost W (ys.length+zs.length)) (fun i => zone 147 149 i ∨ zone 165 167 i)
      (fun t => Vector t 166 (arrivals X zs) ∧
        Vector t 167 ((arrivals X zs).map (extend X ys.toFinset f' xs zs))) := by
  let k := ys.length + zs.length
  have hp : (Rows.descending X zs).Perm zs := List.mergeSort_perm _ _
  have hb : ∀ i ∈ ys, f' i ≤ B := fun i hi => (hv i hi).trans h.space
  have ht := (traffic_len W k).trans (panel_len W k)
  have hc := (sort_traffic W (show zs.length ≤ k by unfold k;omega)).trans
    (Nat.mul_le_mul_left _ (panel_len W k))
  have hs : (Rows.forbidden l r f' xs ys).length ≤ ys.length := by
    unfold Rows.forbidden
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hh : paintCost W zs.length (Rows.forbidden l r f' xs ys).length ≤
      200 * panelCost W k := by
    unfold panelCost
    rw [← mul_assoc]
    exact paint_bound W (by unfold k;omega)
  have he := hp.length_eq
  have hn : ys.length ≤ B := by have := h.space;omega
  unfold k at ht hc hh
  refine (blocked_spec hy hf hr hb hn I).step (by unfold zone;omega) (by omega) ?_
  intro m₁ g₁ y₁
  have h₁ := h.preserve g₁ (by unfold zone;omega)
  refine (backSort_spec (d:=165) h₁ (g₁.vector hz (by decide)) hl I).step
    (by unfold zone changes dest;omega) (by omega) ?_
  intro m₂ g₂ y₂
  have h₂ := h₁.preserve g₂ (by unfold changes dest;omega)
  refine (reverseVec_spec (d:=166) y₂ (h.small (hl.perm hp)) I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₃ g₃ y₃
  have h₃ := h₂.preserve g₃ (by unfold dest;omega)
  have ht' := g₃.vector (g₂.vector y₁ (by decide)) (by decide)
  refine (paint_jobs_spec h₃ ht' y₃ hl hd hv ha I).weaken
    (by unfold tabCost;omega) (by unfold zone changes dest;omega) ?_
  exact fun _ hh he => ⟨hh.vector y₃ (by decide),he⟩

end DSA.RAM.UnitHeap
