/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMExtremes

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box.Fast

def pairWords (ps : Strips.Records) := ps.flatMap fun p => [p.1,p.2]

theorem pairWords_length (ps : Strips.Records) :
    (pairWords ps).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [pairWords] at ih ⊢
    omega

theorem pairWords_eq (ps : Strips.Records) : words (pairWords ps) = Strips.words ps := by
  simp [words,pairWords,Strips.words,List.map_flatMap]

def dualTape :=
  append (single (reg 132 * reg 133))
    (append (single (length 157)) (append (vector 157) (vector 155)))
def cursors := staged Embed.select 158 dualTape (E.lit 2 * length 155)

def transcript (X : Instance ℕ) (b s : ℕ) (xs : List ℕ) :=
  let ys := Strips.rest X b s xs
  Strips.trace (b*s) ys.length 0 liveAll ((Box.byStart X).sort ys) ys

theorem paired (X : Instance ℕ) (b s : ℕ) (hd : xs.Nodup) :
    let ys := Strips.rest X b s xs
    Paired (startOrder X) (endOrder X) liveAll ((Box.byStart X).sort ys) ys :=
  prepared _ _ hd (b*s*s)

theorem transcript_perm (X : Instance ℕ) (hb : 0 < b) (hs : 0 < s) (hd : xs.Nodup) :
    ((transcript X b s xs).map Prod.fst).Perm (Strips.rest X b s xs) := by
  let ys := Strips.rest X b s xs
  have he : ys.filter liveAll = ys := List.filter_eq_self.mpr fun _ _ => rfl
  have hh := Strips.trace_perm (k:=b*s) (n:=ys.length) (paired X b s hd)
    (by rw [he];exact Box.strips_fuel hb hs _) 0
  rw [he] at hh
  exact hh

theorem rest_labels (X : Instance ℕ) (b s : ℕ) (hl : Labels n xs) :
    Labels n (Strips.rest X b s xs) :=
  (((hl.perm ((Box.byStart X).perm _)).drop (b*s*s)).perm
    ((Box.byStop X).perm _)).drop (b*s*s)

theorem dual_cost (W i : ℕ) :
    stagedCost dualTape (2+i+i) (Strips.tick W * (5*i+2)+1) ≤ 500*traffic W i := by
  have h₁ := Nat.mul_le_mul_right (5*i+2) (unit_le W)
  have h₂ := traffic_len W i
  have h₃ : (dualTape.part (reg 1)).cost = 4 := by decide
  unfold stagedCost makeCost callCost tabCost Strips.tick
  rw [h₃]
  unfold traffic at *
  linarith [Nat.zero_le (unitCost W * i)]

theorem cursors_spec (h : Params B W n b s X l r m) (hx : Extremes X b s xs m)
    (hl : Labels n xs) (hd : xs.Nodup) (hs : 2+2*xs.length ≤ W) (I : Words) :
    Produces B I cursors m (500*traffic W xs.length) (changes 158)
      (fun t => Vector t 158 (pairWords (transcript X b s xs))) := by
  let ys := Strips.rest X b s xs
  let zs := (Box.byStart X).sort ys
  have hp : zs.Perm ys := (Box.byStart X).perm _
  have hy : Labels n ys := rest_labels X b s hl
  have hz : Labels n zs := hy.perm hp
  have he : ys.length ≤ xs.length := Strips.lengths _ _ _ _
  have hen : zs.length = ys.length := hp.length_eq
  have hs' : 2+ys.length+ys.length ≤ W := by omega
  have hy' : ∀ i ∈ ys, i ≤ W := fun i hi => (hy i hi).le.trans h.labels
  have hz' : ∀ i ∈ zs, i ≤ W := fun i hi => (hz i hi).le.trans h.labels
  have hv : Paired (startOrder X) (endOrder X) liveAll zs ys := paired X b s hd
  have hd' : zs.Nodup := by
    have hh : zs.filter liveAll = zs := List.filter_eq_self.mpr fun _ _ => rfl
    exact hh ▸ hv.nodup
  have hc : Strips.Valid W (b*s) ys.length zs ys :=
    ⟨hs',h.product,hd',hp.nodup_iff.mp hd',hz',hy'⟩
  have hpack : Strips.Packed (Strips.tape (b*s) zs ys) (b*s) ys.length zs ys := by
    have hh := Strips.packed (b*s) hen.symm
    rw [hen] at hh
    exact hh
  let tape := b*s::zs.length::(zs++ys)
  have ht : Describes B I m dualTape tape := by
    have hb : zs.length ≤ B := by have := h.space;omega
    refine (single_spec (fun t hg => (register (hg.reg h.rows)).mul
      (register (hg.reg h.strips))) (h.product.trans h.space)).append ?_
    exact (single_spec (fun _ hg => (hg.vector hx.left).length) hb).append
      ((hx.left.describes (h.small hz)).append (hx.right.describes (h.small hy)))
  have htape : data tape = Strips.tape (b*s) zs ys := by simp [data,tape,Strips.tape]
  have hlen : tape.length = 2+ys.length+ys.length := by simp [tape,hen];omega
  have hu : (pairWords (transcript X b s xs)).length = 2*ys.length := by
    have hh := (transcript_perm X h.bp h.sp hd).length_eq
    rw [List.length_map] at hh
    rw [pairWords_length,hh]
  have hcost := (dual_cost W ys.length).trans (Nat.mul_le_mul_left 500 (traffic_le he))
  rw [← hlen] at hcost
  have hmain : Produces B I cursors m
      (stagedCost dualTape tape.length (Strips.tick W * (5*ys.length+2)+1))
      (changes 158) (fun t => Vector t 158 (pairWords (transcript X b s xs))) := by
    refine staged_spec ht ?_ ?_ ?_
    · intro t hg
      rw [hu]
      exact (lit 2).mul (hg.vector hx.right (by decide)).length
    · rw [hu]
      have hp' : 0 < Strips.tick W := by unfold Strips.tick;have := Strips.two W;omega
      have := Nat.le_mul_of_pos_left (5*ys.length+2) hp'
      omega
    · intro t hg hv'
      rw [htape] at hg
      rw [pairWords_eq]
      have hh : t 15+Strips.tick W * (5*ys.length+2) ≤ t 12 := by omega
      exact Embed.select_spec I hg hh h.space hpack hc (Nat.mul_pos h.bp h.sp) hv
  exact hmain.relax hcost (fun _ hu => hu)

end DSA.RAM.UnitHeap
