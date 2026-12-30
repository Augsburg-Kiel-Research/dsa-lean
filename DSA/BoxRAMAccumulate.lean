/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMLoop

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (Cohort cohort)
variable {v w : Cohort ℕ}

def amount (v : Cohort ℕ) := v.residual.length + v.ordinary.flatten.length

theorem amount_join (v w : Cohort ℕ) : amount (v.join w) = amount v + amount w := by
  simp only [amount,Cohort.join,List.length_append,List.flatten_append]
  omega

theorem amount_cohort (X : Instance ℕ) (hb : 0 < b) (hs : 0 < s) (xs : List ℕ) :
    amount (cohort X b s xs) = xs.length := by
  rw [amount,← List.length_append]
  exact (Box.group_perm hb hs _ _ _).length_eq

theorem amount_correct (h : Box.Correct X b s xs v) : amount v = xs.length := by
  rw [amount,← List.length_append]
  exact h.perm.length_eq

structure Acc (B a : ℕ) (v : Cohort ℕ) (m : Mem) : Prop where
  reserve : Buffer B m 163 v.residual
  packed : Buffer B m 164 (ordCode a v.ordinary)
  index : m 160 = a + v.ordinary.length
  short : v.ordinary.length ≤ v.ordinary.flatten.length

theorem Acc.next (h : Acc B a v m) (hg : Grew S m t k) (hs : ¬ S 160 := by decide)
    (hy : ¬ S 163 := by decide) (hz : ¬ S 164 := by decide) :
    Acc B a v t := ⟨hg.buffer h.reserve hy,hg.buffer h.packed hz,hg.reg h.index hs,h.short⟩

def issue :=
  batch ▷ paste 163 156 163 ▷ paste 164 162 164

theorem issue_spec (h : Params B W n b s X l r m) (hx : Vector m 146 xs)
    (hl : Labels n xs) (hd : xs.Nodup) (hs : 2+2*k ≤ W)
    (ha : Acc B a v m) (hg : a+k ≤ B) (hk : amount v + xs.length ≤ k) (I : Words) :
    Produces B I issue m (1100*traffic W k) (zone 150 164)
      (Acc B a (v.join (cohort X b s xs))) := by
  let w := cohort X b s xs
  have he : amount w = xs.length := amount_cohort X h.bp h.sp xs
  have hv := ha.short
  have hw : w.ordinary.length ≤ w.ordinary.flatten.length :=
    (regular_cohort X h.bp s xs).short
  have ht := traffic_le (W:=W) (show xs.length ≤ k by omega)
  have ht' := traffic_len W k
  unfold amount at he hk
  refine (batch_spec h hx hl hd (by omega) ha.index (by omega) I).step
    (by unfold zone;omega) (by omega) ?_
  intro m₁ g₁ y₁
  change Batch B _ w m₁ at y₁
  have hz := (g₁.buffer ha.reserve).paste (d:=163) y₁.reserve I
  refine hz.step (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₂ g₂ y₂
  have hu := (g₂.buffer (g₁.buffer ha.packed)).paste (d:=164) (g₂.buffer y₁.packed) I
  rw [ordCode_length,ordCode_length] at hu
  refine hu.weaken (by unfold tabCost;omega) (by unfold zone dest;omega) ?_
  intro t hh hp
  rw [← ordCode_append] at hp
  refine ⟨hh.buffer y₂,hp,?_,?_⟩
  · rw [hh.reg (g₂.reg y₁.index),Cohort.join,List.length_append,add_assoc]
  · change (v.ordinary++w.ordinary).length ≤ (v.ordinary++w.ordinary).flatten.length
    rw [List.length_append,List.flatten_append,List.length_append]
    omega

def beginAcc := blank 163 ▷ blank 164 ▷ set (.lit 145) (.lit 1)

theorem beginAcc_spec (ha : m 160 = a) (hb : 1 ≤ B) (I : Words) :
    Produces B I beginAcc m 13 (zone 145 164)
      (fun t => Acc B a Dispatch.zero t ∧ t 145 = 1) := by
  refine (empty_buffer B I m (d:=163)).step (by unfold zone dest;omega) (by decide) ?_
  intro t ht hv
  refine (empty_buffer B I t (d:=164)).step (by unfold zone dest;omega) (by decide) ?_
  intro u hu hw
  refine (scalar (d:=145) (lit 1) hb).weaken (by decide) (by unfold zone dest;omega) ?_
  intro v hg hp
  exact ⟨⟨hg.buffer (hu.buffer hv),hg.buffer hw,hg.reg (hu.reg (ht.reg ha)),le_rfl⟩,hp⟩

end DSA.RAM.UnitHeap
