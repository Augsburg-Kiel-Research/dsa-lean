/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupLiftVector

@[expose] public section

namespace DSA.RAM.Grouping.Bridge
open Exact Exact.Term AuxCatalogue
open scoped DSA.RAM.Block

variable {B a b k l d i j y x q w : ℕ} {m n t v : Mem} {I : Words}
    {ι : Type} {D : AuxCatalogue.Data ι B} {p : D.Group} {xs : List ι}

variable {ys : List ℕ}
def stash := backup ▷ collect 3 0 ▷ collect 4 1 ▷ collect 2 2
def startTop (a k : ℕ) := atVector a k 3
def saveTime (k : ℕ) := 770+9*(k+1)

theorem advanceAt (a k j : ℕ) : atVector a k (j+1) = atVector a k j + (k+1) := by
  unfold atVector
  rw [Nat.succ_mul];omega

theorem afterAt (a k j : ℕ) : a+256 ≤ atVector a k j := Nat.le_add_right ..

theorem merge (h : Area (patch a k) m n) (p : Area (patch (a+k) l) n t) :
    Area (patch a (k+l)) m t := by
  intro i hi
  unfold patch at hi
  exact (p _ (by unfold patch;omega)).trans (h _ (by unfold patch;omega))

theorem Backed.later (h : Backed a m n) (p : Area (patch b k) n t) (ha : 256 ≤ a)
    (hu : a+256 ≤ b) : Backed a m t :=
  h.keep fun _ _ _ => p _ (by unfold patch;omega)

theorem PlacedAt.later (h : PlacedAt m a ys) (p : Area (patch b k) m n) (ha : 256 ≤ a)
    (hu : a+ys.length+1 ≤ b) : PlacedAt n a ys :=
  ⟨(p _ (by unfold patch;omega)).trans h.len,
    fun i hi => (p _ (by unfold patch;omega)).trans (h.elems i hi)⟩

structure SavedInput (D : AuxCatalogue.Data ι B) (xs : List ι) (m n : Mem) : Prop where
  reads : Reads D.a m n
  after : ∀ i, startTop D.a xs.length ≤ i → n i = m i
  stored : Backed D.a m n
  first : PlacedAt n (atVector D.a xs.length 0) (values D xs m 3)
  last : PlacedAt n (atVector D.a xs.length 1) (values D xs m 4)
  size : PlacedAt n (atVector D.a xs.length 2) (values D xs m 2)

theorem bound_next (D : AuxCatalogue.Data ι B) (xs : List ι) (m : Mem) (d j : ℕ) :
    atVector D.a xs.length j + (values D xs m d).length + 1 =
      atVector D.a xs.length (j+1) := by
  rw [advanceAt,values,List.length_map,add_assoc]

theorem stash_spec (h : Local D xs m l) (I : Words) :
    ∃ t, Runs B I stash m t (saveTime xs.length) ∧ SavedInput D xs m t := by
  have hb : D.a ≤ B := (Nat.le_add_right _ _).trans D.fits
  obtain ⟨u,hu,ha,h₀⟩ := backup_spec I h.space hb h.mem h.site
  have h₁ : Reads D.a m u := fun _ _ _ => ha _ (by unfold patch;omega)
  obtain ⟨v,hv,hv',hv₁⟩ := h.one h₁ I 3 0
  have h₂ := h₁.next (Nat.le_trans (Nat.le_add_right _ _) (afterAt ..)) hv'
  obtain ⟨w,hw,hw',hw₁⟩ := h.one h₂ I 4 1
  have h₃ := h₂.next (Nat.le_trans (Nat.le_add_right _ _) (afterAt ..)) hw'
  obtain ⟨z,hz,hz',hz₁⟩ := h.one h₃ I 2 2
  have h₄ := h₃.next (Nat.le_trans (Nat.le_add_right _ _) (afterAt ..)) hz'
  have hr := hu.seq (hv.seq (hw.seq hz))
  have top (j : ℕ) : 256 ≤ atVector D.a xs.length j := (Nat.le_add_left _ _).trans (afterAt ..)
  have he : atVector D.a xs.length 1 ≤ atVector D.a xs.length 2 := by rw [advanceAt _ _ 1];omega
  have sv := h₀.later hv' h.space (afterAt ..)
  have sw := sv.later hw' h.space (afterAt ..)
  have sz := sw.later hz' h.space (afterAt ..)
  have pv := hv₁.later hw' (top 0) (bound_next ..).le
  have pw := hw₁.later hz' (top 1) (bound_next ..).le
  have pz := pv.later hz' (top 0) ((bound_next ..).le.trans he)
  refine ⟨_,hr.weaken (by unfold saveTime;omega),h₄,?_,sz,pz,pw,hz₁⟩
  intro i hi
  unfold startTop at hi
  rw [advanceAt _ _ 2,advanceAt _ _ 1,advanceAt _ _ 0] at hi
  unfold atVector at hi
  rw [hz' i (by unfold patch atVector;omega),hw' i (by unfold patch atVector;omega),
    hv' i (by unfold patch atVector;omega),ha i (by unfold patch;omega)]

end DSA.RAM.Grouping.Bridge
