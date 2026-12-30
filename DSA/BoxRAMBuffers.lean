/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMRowsPass

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box.Algorithm (Output)
variable {v w : Output ℕ} {f' : ℕ → ℕ} {p q z : ℕ}

/-- An aligned pair of arrays. The representation allows the residual
labels to occur in paint order, together with the corresponding rows. -/
structure Pair (B p q : ℕ) (ys : List ℕ) (f : ℕ → ℕ) (m : Mem) : Prop where
  labels : Buffer B m p ys
  colors : Buffer B m q (ys.map f)

def Stored (B a p q z : ℕ) (v : Output ℕ) (m : Mem) :=
  ∃ ys : List ℕ, ys.Perm v.1.residual ∧ Pair B p q ys v.2 m ∧
    Buffer B m z (ordCode a v.1.ordinary)

structure Result (B a : ℕ) (v : Output ℕ) (m : Mem) : Prop where
  data : Stored B a 166 167 164 v m
  index : m 160 = a + v.1.ordinary.length

theorem Grew.pair (h : Grew S m t k) (hx : Pair B p q ys f' m) (hp : ¬ S p := by decide)
    (hq : ¬ S q := by decide) : Pair B p q ys f' t :=
  ⟨h.buffer hx.labels hp,h.buffer hx.colors hq⟩

theorem Grew.stored (h : Grew S m t k) (hx : Stored B a p q z v m) (hp : ¬ S p := by decide)
    (hq : ¬ S q := by decide) (hz : ¬ S z := by decide) : Stored B a p q z v t := by
  obtain ⟨ys,hy,hv,hw⟩ := hx
  exact ⟨ys,hy,h.pair hv hp hq,h.buffer hw hz⟩

theorem Grew.result (h : Grew S m t k) (hx : Result B a v m) (hp : ¬ S 166 := by decide)
    (hq : ¬ S 167 := by decide) (hz : ¬ S 164 := by decide) (hi : ¬ S 160 := by decide) :
    Result B a v t := ⟨h.stored hx.data hp hq hz,h.reg hx.index hi⟩

theorem Pair.congr {f g : ℕ → ℕ} (h : Pair B p q ys f m) (he : ∀ i ∈ ys, g i = f i) :
    Pair B p q ys g m := by
  refine ⟨h.labels,?_⟩
  rw [List.map_congr_left he]
  exact h.colors

def inheritRows := paste 141 166 141 ▷ paste 139 167 139

theorem inheritRows_spec (hy : Pair B 141 139 ys f' m) (hz : Pair B 166 167 zs f' m)
    (I : Words) :
    Produces B I inheritRows m (12*(ys.length+zs.length+1))
      (fun i => dest 141 i ∨ dest 139 i) (Pair B 141 139 (ys++zs) f') := by
  refine (hy.labels.paste (d:=141) hz.labels I).step
    (by tauto) (by unfold tabCost;omega) ?_
  intro t ht hv
  have hh := (ht.buffer hy.colors).paste (d:=139) (ht.buffer hz.colors) I
  rw [List.length_map,List.length_map,← List.map_append] at hh
  exact hh.weaken (by unfold tabCost;omega) (by tauto) fun _ hh he => ⟨hh.buffer hv,he⟩

def fuse := paste 166 170 166 ▷ paste 167 171 167 ▷ paste 164 172 164

theorem fuse_spec (h : Stored B a 166 167 164 v m)
    (h' : Stored B (a+v.1.ordinary.length) 170 171 172 w m)
    (hi : m 160 = a+v.1.ordinary.length+w.1.ordinary.length)
    (hl : ∀ i ∈ v.1.residual, f' i = v.2 i) (hr : ∀ i ∈ w.1.residual, f' i = w.2 i)
    (hk : amount v.1 + amount w.1 ≤ k) (I : Words) :
    Produces B I fuse m (30*(k+1)) (zone 164 167)
      (Result B a (v.1.join w.1,f')) := by
  obtain ⟨ys,hy,hv,hu⟩ := h
  obtain ⟨zs,hz,hw,ht⟩ := h'
  have hv' := hv.congr (fun i hi => hl i (hy.mem_iff.mp hi))
  have hw' := hw.congr (fun i hi => hr i (hz.mem_iff.mp hi))
  have := hy.length_eq
  have := hz.length_eq
  unfold amount at hk
  refine (hv'.labels.paste (d:=166) hw'.labels I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₁ g₁ y₁
  have hp := (g₁.buffer hv'.colors).paste (d:=167) (g₁.buffer hw'.colors) I
  rw [List.length_map,List.length_map,← List.map_append] at hp
  refine hp.step (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₂ g₂ y₂
  have hh := (g₂.buffer (g₁.buffer hu)).paste (d:=164) (g₂.buffer (g₁.buffer ht)) I
  rw [ordCode_length,ordCode_length,← ordCode_append] at hh
  refine hh.weaken (by unfold tabCost;omega) (by unfold zone dest;omega) ?_
  intro t hg h'
  refine ⟨⟨ys++zs,hy.append hz,⟨hg.buffer (g₂.buffer y₁),hg.buffer y₂⟩,h'⟩,?_⟩
  change t 160 = a+(v.1.ordinary ++ w.1.ordinary).length
  rw [List.length_append,← add_assoc]
  exact hg.reg (g₂.reg (g₁.reg hi))

end DSA.RAM.UnitHeap
