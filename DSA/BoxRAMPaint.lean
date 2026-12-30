/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMBlocked

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box.Algorithm (extend)
variable {f' : ℕ → ℕ}

def paintTape := append (single (E.lit 2 + length 149))
  (append (single (reg 131)) (append (vector 149) (pairs 166)))
def paintJobs := staged Embed.color 167 paintTape (length 166)
def paintCost (W x y : ℕ) := stagedCost paintTape (2+y+2*x) (Rows.amount W y x+1)
def arrivals (X : Instance ℕ) (zs : List ℕ) := (Rows.descending X zs).reverse

theorem arrivals_perm (X : Instance ℕ) (zs : List ℕ) : (arrivals X zs).Perm zs :=
  (List.reverse_perm _).trans (List.mergeSort_perm _ _)

theorem paint_eq (h : Recover.Ranked X l r) (f' : ℕ → ℕ) (xs ys zs : List ℕ) :
    words ((arrivals X zs).map (extend X ys.toFinset f' xs zs)) =
      (Rows.painted X (Rows.forbidden l r f' xs ys).toFinset (Rows.descending X zs)).reverse := by
  have hp : (Rows.descending X zs).Perm zs := List.mergeSort_perm _ _
  rw [words,arrivals,List.map_reverse,List.map_reverse,List.map_map,Rows.painted]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [Function.comp_apply,extend]
  dsimp only
  rw [ite_eq_left (hp.mem_iff.mp hi),Rows.forbidden_eq h]
  rfl

theorem paint_jobs_spec (h : Input B W n X l r m)
    (hx : Vector m 149 (Rows.forbidden l r f' xs ys))
    (hz : Vector m 166 (arrivals X zs)) (hl : Labels n zs) (hd : zs.Nodup)
    (hv : ∀ i ∈ ys, f' i ≤ W) (ha : 2+ys.length+2*zs.length ≤ W) (I : Words) :
    Produces B I paintJobs m (paintCost W zs.length (Rows.forbidden l r f' xs ys).length)
      (changes 167) (fun u => Vector u 167 ((arrivals X zs).map (extend X ys.toFinset f' xs zs))) := by
  let fs := Rows.forbidden l r f' xs ys
  let us := Rows.descending X zs
  let tape := (2+fs.length)::W::(fs++Marks.pairs l r (arrivals X zs))
  have hs : fs.length ≤ ys.length := by
    unfold fs Rows.forbidden
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hw : ∀ i ∈ fs, i ≤ W := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact hv _ (List.mem_filter.mp hj).1
  have hp : us.Perm zs := List.mergeSort_perm _ _
  have hp' := arrivals_perm X zs
  have ht : Describes B I m paintTape tape := by
    have hh : 2+fs.length ≤ B := by have := h.space;omega
    refine (single_spec (fun t hg => (lit 2).add (hg.vector hx).length) hh).append ?_
    refine (single_spec (fun _ hg => register (hg.reg h.width)) h.space).append ?_
    exact (hx.describes (fun i hi => (hw i hi).trans h.space)).append
      (pairs_spec h hz (hl.perm hp') I)
  have he : tape.length = 2+fs.length+2*zs.length := by
    simp only [tape,List.length_cons,List.length_append,Marks.pairs_length,hp'.length_eq]
    omega
  have ho : (Rows.amount W fs.length zs.length + 1) ≥ zs.length := by
    have hv : 0 < Rows.charge W (fs.length+zs.length) := by
      unfold Rows.charge
      have := Strips.two W
      omega
    have := Nat.le_mul_of_pos_right (zs.length+1) hv
    unfold Rows.amount
    omega
  change Produces _ _ _ _ (paintCost W zs.length fs.length) _ _
  unfold paintCost
  rw [← he]
  refine staged_spec ht ?_ ?_ ?_
  · intro t hg
    rw [List.length_map]
    exact (hg.vector hz (by decide)).length
  · rw [List.length_map,hp'.length_eq]
    exact ho
  · intro t hg hu
    rw [paint_eq h.ranked]
    rw [← hp.length_eq] at hu ⊢
    have hu' : t 15 + Rows.amount W fs.length us.length ≤ t 12 := by omega
    have ha' : 2+fs.length+2*us.length ≤ W := by rw [hp.length_eq];omega
    exact Embed.color_spec I hg hu' h.space h.ranked (Rows.descending_sorted X zs)
      (hp.nodup_iff.mpr hd) ha'
      (fun i hi => h.cap _ (hl i (hp.mem_iff.mp hi))) hw

theorem paint_bound (W : ℕ) (h : x+y ≤ k) :
    paintCost W x y ≤ 200 * traffic W k * (k+1) := by
  have hw := unit_le W
  have ht := unit_pos W
  have hh : (paintTape.part (reg 1)).cost = 5 := by decide
  have h₁ := Nat.mul_le_mul (show y+1 ≤ k+1 by omega) hw
  have h₂ := Nat.mul_le_mul (show x+1 ≤ k+1 by omega) hw
  have h₃ := Nat.mul_le_mul (show x+1 ≤ k+1 by omega)
    (Nat.mul_le_mul (show y+x+2 ≤ 2*(k+1) by omega) hw)
  have h₄ := traffic_len W k
  unfold paintCost stagedCost makeCost callCost tabCost Rows.amount Rows.charge Rows.initial
  rw [hh]
  unfold traffic at *
  linarith [Nat.zero_le (unitCost W * k),Nat.zero_le (unitCost W * k*k)]

end DSA.RAM.UnitHeap
