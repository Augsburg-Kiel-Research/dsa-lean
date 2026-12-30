/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxMultiPrepare

@[expose] public section

namespace DSA.RAM.UnitHeap.Multi
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B W n i j k d a x y w : ℕ} {D : Data B W} {P A : Pool W}
    {S T : ℕ → Prop} {m t u : Mem} {I : Words} {f g : ℕ → ℕ} {e : E}
    {c o z : Cmd} {xs ys : List ℕ}


def rewriteChild (d : ℕ) (yes no : E) :=
  tab d (reg 193) (branch .less (entry 206 (reg 1)) (reg 130) (put yes) (put no))

theorem rewriteChild_spec {yes no : E} (hn : m 193 = n) (ha : m 130 = a)
    (hx : Vector m 206 (fields n f))
    (hy : ∀ i < n, f i < a → ∀ t, ReadOnly m t → Term B I t (reg 1) i →
      Term B I t (entry 206 (reg 1)) (f i) → Term B I t yes (g i))
    (hz : ∀ i < n, ¬ f i < a → ∀ t, ReadOnly m t → Term B I t no (g i))
    (hb : ∀ i < n, g i ≤ B)
    (hd : Slot d := by decide) (hyes : Fit yes := by decide) (hno : Fit no := by decide) :
    Produces B I (rewriteChild d yes no) m (tabCost n 2) (dest d)
      (fun t => Vector t d (fields n g)) := by
  refine tab_field (register hn) ?_ hd
  intro i hi t ht he
  have hc := (ht.vector hx).field he hi
  refine Fills.branch (n:=1) (hc.lt (register (ht.reg ha))) ?_ ?_
  · intro hm
    exact fill (hy i hi hm t ht he hc) (hb _ hi) hyes
  · intro hm
    exact fill (hz i hi hm t ht) (hb _ hi) hno

def expandHost := rewriteChild 202 (entry 139 (entry 206 (reg 1))) (reg 193)
def expandNum := rewriteChild 203
  (power (E.size (reg 222) - reg 204) * entry 140 (entry 206 (reg 1)) + entry 203 (reg 1))
  (.lit 0)
def expand := expandHost ▷ expandNum ▷ copyPtr 137 200 ▷ copyPtr 138 201

variable {Q : Deck W} {row : ℕ → ℕ}

theorem expandHost_spec (v : ActiveBand D k j P) (h : Cycle D k j P m)
    (ha : m 130 = P.deck.size+D.n) (hx : Vector m 206 (fields D.n (D.child P k j)))
    (hf : Vector m 139 (fields (P.deck.size+D.n) f))
    (hn : Column D k j (D.lift P k j Q f row)) (I : Words) :
    Produces B I expandHost m (tabCost D.n 2) (dest 202)
      (fun t => Vector t 202 (fields D.n (D.lift P k j Q f row).host)) := by
  refine rewriteChild_spec h.ready.count ha hx ?_ ?_ ?_
  · intro i _ hi t ht _ hc
    simp only [Data.lift,ite_eq_left hi]
    exact (ht.vector hf).field hc hi
  · intro i _ hi t ht
    simp only [Data.lift,ite_eq_right hi]
    exact register (ht.reg h.ready.count)
  · exact fun _ hi => (hn.toSound.all (D.current_le k j) hi).1.trans v.b.nb

theorem expandNum_spec (v : ActiveBand D k j P) (h : Ready D m)
    (hj : m 204 = j) (ha : m 130 = P.deck.size+D.n)
    (hx : Vector m 206 (fields D.n (D.child P k j)))
    (hy : Vector m 203 (fields D.n P.num)) (hf : Vector m 140 (fields (P.deck.size+D.n) row))
    (hn : Column D k j (D.lift P k j Q f row)) (I : Words) :
    Produces B I expandNum m (tabCost D.n 2) (dest 203)
      (fun t => Vector t 203 (fields D.n (D.lift P k j Q f row).num)) := by
  refine rewriteChild_spec h.count ha hx ?_ ?_ ?_
  · intro i hi hm t ht he hc
    simp only [Data.lift,ite_eq_left hm]
    have hu := ((register (B:=B) (I:=I) (ht.reg h.scale)).size.sub
      (register (ht.reg hj)) v.band.le).pow (v.b.pow (Nat.sub_le D.J j))
    exact (hu.mul ((ht.vector hf).field hc hm)).add ((ht.vector hy).field he hi)
  · intro i _ hm t ht
    simp only [Data.lift,ite_eq_right hm]
    exact lit 0
  · exact fun _ hi => (hn.toSound.all (D.current_le k j) hi).2.1.trans v.b.db

theorem expand_spec (v : ActiveBand D k j P) (h : Cycle D k j P m)
    (ha : m 130 = P.deck.size+D.n) (hx : Vector m 206 (fields D.n (D.child P k j)))
    (hl : Vector m 137 (fields Q.size Q.l)) (hr : Vector m 138 (fields Q.size Q.r))
    (hf : Vector m 139 (fields (P.deck.size+D.n) f))
    (hg : Vector m 140 (fields (P.deck.size+D.n) row))
    (hn : Column D k j (D.lift P k j Q f row)) (I : Words) :
    Produces B I expand m D.fee (SlotRange 200 203) (Local D (D.lift P k j Q f row)) := by
  refine (expandHost_spec v h ha hx hf hn I).step (by unfold SlotRange dest;omega)
    (by unfold Data.fee tabCost;omega) ?_
  intro t ht hy
  have h₁ := h.ready.keep ht (by unfold dest;omega)
  refine (expandNum_spec v h₁ (ht.reg h.band) (ht.reg ha) (ht.vector hx (by decide))
    (ht.vector h.state.num (by decide)) (ht.vector hg (by decide)) hn I).step
    (by unfold SlotRange dest;omega) (by unfold Data.fee tabCost;omega) ?_
  intro u hu hz
  have hh := ht.trans hu
  refine (copyPtr_spec (d:=200) (hh.vector hl (by decide)) B I).step
    (by unfold SlotRange dest;omega) (by unfold Data.fee tabCost;omega) ?_
  intro z hs hl'
  refine (copyPtr_spec (d:=201) ((hh.trans hs).vector hr (by decide)) B I).weaken
    (by unfold Data.fee tabCost;omega) (by unfold SlotRange dest;omega) ?_
  intro x hb hr'
  exact ⟨hb.vector hl' (by decide),hr',
    (hu.trans (hs.trans hb)).vector hy (by decide),(hs.trans hb).vector hz (by decide)⟩

end DSA.RAM.UnitHeap.Multi
