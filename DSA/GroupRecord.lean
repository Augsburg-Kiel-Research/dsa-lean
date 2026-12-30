/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupLogCount

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ}
open DSA.Machine.Boxing (Item Entry item)
open DSA.Machine.Boxing.Outer (Answer combine)
open DSA.Machine.Tiny.Forest (answer)
variable {Y Z : Answer} {gs : List (List ι)} {f : ι → ℕ}
variable {ys zs : List ℕ} {b : ℕ} {F : ℕ → ℕ} {e : E}

def record := recordTag ▷ recordRow ▷ recordMember ▷ recordGroup ▷ updateCounts
def recordRegs (i : ℕ) := i = 51 ∨ (54 ≤ i ∧ i ≤ 56)
def recordCols (d : ℕ) := 27 ≤ d ∧ d ≤ 30

theorem logArea.zone (R : ℕ) (h : Area (logArea d k) m n)
    (hk : k ≤ N) (hd : recordCols d) : Preserves N R recordRegs recordCols m n := by
  apply h.mono
  rintro j (rfl|⟨i,hi,he⟩)
  · exact .inl ⟨by decide,.inl rfl⟩
  · exact .inr (.inl ⟨d,by unfold recordCols at hd;omega,hd,i,small_slot (hi.trans_le hk) _,he⟩)

theorem recordHeader (N R : ℕ) (h : Writes 54 56 m n) :
    Preserves N R recordRegs recordCols m n := by
  intro i hi
  apply h
  by_contra he
  exact hi (.inl ⟨by omega,.inr ⟨by omega,by omega⟩⟩)

theorem Strip.counts (h : Strip m d ys) (hw : Writes 54 56 m n) : Strip n d ys :=
  fun i hi => (hw _ (by unfold loc;omega)).trans (h i hi)

theorem record_spec (R : ℕ) (I : Words) (hv : Exact.Valid B I) (hm : Small B m)
    (h : Journal Y m) (g : Chunk Z m) (hb : SpaceFor Y Z N) (hn : N ≤ B) :
    ∃ n, Runs B I record m n (6*Catalogue.amount Z+11) ∧
      Preserves N R recordRegs recordCols m n ∧ Journal (combine Y Z) n := by
  have hc : Counts Y Z m := ⟨h.residual,h.groups,h.total,g.residual,g.groups,g.total⟩
  have hs := hb.weaken hn
  obtain ⟨a,ha,pa,h1⟩ := recordTag_spec I g hm hc.old1 h.first
  have ca := hc.keep pa
  have ga := g.keep pa (by decide) (by decide)
  have ma := remains_small ha hv hm
  obtain ⟨b,hb',pb,h2⟩ := recordRow_spec I ga ma ca.old1
    (h.second.move pa (by decide) (by decide) (by decide))
  have cb := ca.keep pb
  have gb := ga.keep pb (by decide) (by decide)
  have mb := remains_small hb' hv ma
  obtain ⟨c,hc',pc,h3⟩ := recordMember_spec I gb mb cb.old3
    ((h.third.move pa (by decide) (by decide) (by decide)).move pb (by decide) (by decide) (by decide))
  have cc := cb.keep pc
  have gc := gb.keep pc (by decide) (by decide)
  have mc := remains_small hc' hv mb
  have hh := ((h.fourth.move pa (by decide) (by decide) (by decide)).move pb
    (by decide) (by decide) (by decide)).move pc (by decide) (by decide) (by decide)
  obtain ⟨d,hd,pd,h4⟩ := recordGroup_spec I gc mc cc.old3 cc.old2 hh hs.groups
  obtain ⟨e,he,pe,he1,he2,he3⟩ := updateCounts_spec I (cc.keep pd) hs
  have hu := ha.seq (hb'.seq (hc'.seq (hd.seq he)))
  have ht := Area.trans (logArea.zone R pa hb.labels (by unfold recordCols;decide))
    (Area.trans (logArea.zone R pb hb.labels (by unfold recordCols;decide))
      (Area.trans (logArea.zone R pc hb.members (by unfold recordCols;decide))
        (Area.trans (logArea.zone R pd hb.members (by unfold recordCols;decide))
          (recordHeader N R pe))))
  refine ⟨_,hu.weaken (by unfold Catalogue.amount;omega),ht,he1,he2,he3,?_,?_,?_,h4.counts pe⟩
  · exact (((h1.move pb (by decide) (by decide) (by decide)).move pc
      (by decide) (by decide) (by decide)).move pd (by decide) (by decide) (by decide)).counts pe
  · exact ((h2.move pc (by decide) (by decide) (by decide)).move pd
      (by decide) (by decide) (by decide)).counts pe
  · exact (h3.move pd (by decide) (by decide) (by decide)).counts pe

end DSA.RAM.Grouping
