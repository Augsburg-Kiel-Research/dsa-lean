/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiReset

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


def replace (d : ℕ) (e : E) := tab d (reg 193)
  (branch .less (entry 202 (reg 1)) (reg 193) (put e) (put (entry d (reg 1))))

theorem replace_spec (hn : m 193 = n) (hv : Vector m 202 (fields n f))
    (ha : Vector m d (fields n g)) {z : ℕ → ℕ}
    (hy : ∀ i < n, f i < n → ∀ t, ReadOnly m t → Term B I t (reg 1) i →
      Term B I t e (z i))
    (hz : ∀ i < n, ¬ f i < n → z i = g i)
    (hb : ∀ i < n, z i ≤ B)
    (hd : Slot d := by decide) (hyes : Fit e := by decide)
    (hno : Fit (entry d (reg 1)) := by decide) :
    Produces B I (replace d e) m (tabCost n 2) (dest d)
      (fun t => Vector t d (fields n z)) := by
  refine tab_field (register hn) ?_ hd
  intro i hi t ht he
  have hc := (ht.vector hv).field he hi
  refine Fills.branch (n:=1) (hc.lt (register (ht.reg hn))) ?_ ?_
  · intro hm
    exact fill (hy i hi hm t ht he) (hb _ hi) hyes
  · intro hm
    exact fill (((ht.vector ha).field he hi).eq (hz i hi hm).symm) (hb _ hi) hno

def writePositions :=
  replace 212 (length 210 + entry 202 (reg 1)) ▷
  replace 213 (entry 203 (reg 1)) ▷
  replace 214 (reg 205 * power (E.size (reg 222)))

structure Positions (D : Data B W) (A : Pool W) (m : Mem) : Prop where
  host : Vector m 212 (fields D.n A.host)
  num : Vector m 213 (fields D.n A.num)
  den : Vector m 214 (fields D.n A.den)

theorem writePositions_spec (b : Bounds D) (h : Cycle D k 0 P m)
    (hp : Column D k 0 P) (ha : Global D A m) (hh : Done D (k+1) (Pool.combine D.n A P))
    (I : Words) :
    Produces B I writePositions m (3*tabCost D.n 2) (SlotRange 212 214)
      (Positions D (Pool.combine D.n A P)) := by
  have hb (i) (hi : i < D.n) := hh.toSound.all (D.past_le _) hi
  let R := Pool.combine D.n A P
  have hs : Produces B I (replace 212 (length 210 + entry 202 (reg 1))) m
      (tabCost D.n 2) (dest 212) (fun u => Vector u 212 (fields D.n R.host)) := by
    refine replace_spec h.ready.count h.state.host ha.host ?_ ?_
      (fun i hi => (hb i hi).1.trans b.nb)
    · intro i hi hm t ht he
      simp only [R,Pool.combine,ite_eq_left hm]
      exact (field_size (ht.vector ha.left)).add ((ht.vector h.state.host).field he hi)
    · intro i hi hm
      simp [R,Pool.combine,hm]
  refine hs.step (by unfold SlotRange dest;omega) (by omega) ?_
  intro t ht hx
  have h₁ := h.keep ht (by unfold dest;omega)
  have hn : Produces B I (replace 213 (entry 203 (reg 1))) t
      (tabCost D.n 2) (dest 213) (fun u => Vector u 213 (fields D.n R.num)) := by
    refine replace_spec h₁.ready.count h₁.state.host (ht.vector ha.num (by decide)) ?_ ?_
      (fun i hi => (hb i hi).2.1.trans b.db)
    · intro i hi hm u hu he
      simp only [R,Pool.combine,ite_eq_left hm]
      exact (hu.vector h₁.state.num).field he hi
    · intro i hi hm
      simp [R,Pool.combine,hm]
  refine hn.step (by unfold SlotRange dest;omega) (by omega) ?_
  intro u hu hy
  have h₂ := h₁.keep hu (by unfold dest;omega)
  have hd : Produces B I (replace 214 (reg 205 * power (E.size (reg 222)))) u
      (tabCost D.n 2) (dest 214) (fun t => Vector t 214 (fields D.n R.den)) := by
    refine replace_spec h₂.ready.count h₂.state.host ((ht.trans hu).vector ha.den (by decide))
      ?_ ?_ (fun i hi => (hb i hi).2.2.trans b.db)
    · intro i hi hm z hz _
      have hv : i ∈ D.current k 0 := by
        by_contra ht
        exact hm.ne (hp.missing _ hi ht).1
      simp only [R,Pool.combine,ite_eq_left hm,hp.constant _ hv]
      exact (register (hz.reg h₂.col)).mul ((register (hz.reg h₂.ready.scale)).size.pow
        (b.pow le_rfl))
    · intro i hi hm
      simp [R,Pool.combine,hm]
  refine hd.weaken (by omega) (by unfold SlotRange dest;omega) ?_
  exact fun _ hg hz => ⟨(hu.trans hg).vector hx (by decide),hg.vector hy (by decide),hz⟩

def closeColumn := writePositions ▷ paste 210 200 210 ▷ paste 211 201 211 ▷ inc 205

theorem closeColumn_spec (b : Bounds D) (h : Slide D k 0 m)
    (ha : Global D A m) (hd : Done D k A) (hk : 2*D.p ≤ k) (hu : k < 4*D.p) (I : Words) :
    Produces B I closeColumn m D.fee (SlotRange 205 214) (Position D (k+1)) := by
  obtain ⟨P,h,hp⟩ := h
  have hs := hd.add hp hk
  have hn : A.deck.size + P.deck.size ≤ D.n := hs.size.trans (D.past_le _)
  refine (writePositions_spec b h hp ha hs I).step (by unfold SlotRange;omega)
    (by unfold Data.fee tabCost;omega) ?_
  intro t ht hx
  refine (append_spec (d:=210) (ht.vector ha.left (by decide)) (ht.vector h.state.left (by decide))
    (b.left A.deck) (b.left P.deck) I).step (by unfold SlotRange dest;omega)
    (by unfold Data.fee tabCost;omega) ?_
  intro u hg hl
  have hh := ht.trans hg
  refine (append_spec (d:=211) (hh.vector ha.right (by decide)) (hh.vector h.state.right (by decide))
    (b.right A.deck) (b.right P.deck) I).step (by unfold SlotRange dest;omega)
    (by unfold Data.fee tabCost;omega) ?_
  intro z hz hr
  have hc := hh.trans hz
  refine (scalar (d:=205) ((register (hc.reg h.col)).add (lit 1)) (b.kb hu)).weaken
    (by unfold Data.fee tabCost;omega) (by unfold SlotRange dest;omega) ?_
  intro y hy he
  have hv := hg.trans (hz.trans hy)
  exact ⟨_,h.ready.keep (ht.trans hv) (by unfold SlotRange dest;omega),he,
    ⟨(hz.trans hy).vector hl (by decide),hy.vector hr (by decide),hv.vector hx.host (by decide),
      hv.vector hx.num (by decide),hv.vector hx.den (by decide)⟩,hs⟩

end DSA.RAM.UnitHeap.Multi
