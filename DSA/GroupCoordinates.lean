/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPlaced

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

variable {P Q : ℕ → Prop}

variable {u : Call ι} {S : Finset ι}

open DSA.Box.Ordinary DSA.Box.Auxiliary Finset
open DSA.Machine.Boxing (item)
open DSA.Machine.Tiny (entries labels)
open DSA.Machine.Tiny.Forest (answer)
variable {xs rs : List ι} {gs : List (List ι)} {f : ι → ℕ} {a₀ : ℚ → ℕ}

open DSA.Machine.Tiny
variable {P₀ : DSA.Box.Ordinary.Plan C.X C.τ univ rs.toFinset (labels gs)}
variable {F : Roster C}
theorem ordinary_after (h : Staged F m)
    (ha : Area (AuxCatalogue.work (F.data (m 5) h.space)) m n) :
    ∃ (l : DSA.Box.Layout C.X C.τ (univ \ F.residual.toFinset) (F.plan.boxes C.small.pos))
      (e : F.plan.Label ≃ Fin (m 5)), Coordinates l C.tag C.w 0 e n := by
  obtain ⟨e,he⟩ := h.ordinary
  have ht := C.small.pos
  have h1 : C.τ ≤ 1 := C.small.small.trans (by norm_num)
  obtain ⟨hw,hs⟩ := F.plan.internal ht h1
  let l : DSA.Box.Layout C.X C.τ (univ \ F.residual.toFinset) (F.plan.boxes ht) :=
    ⟨F.plan.assigned,fun i => F.plan.offset (F.plan.owner i) i.val,
      F.plan.lifetime ht,hw,fun i j hn _ => hs i j hn⟩
  have hi (j : F.plan.Label) (d : ℕ) (hd : 12 ≤ d ∧ d ≤ 14) :=
    ha _ (AuxCatalogue.work.old (F.data (m 5) h.space) hd (e j).isLt)
  have hc (i : ↥(univ \ F.residual.toFinset)) (d : ℕ) (hd : 9 ≤ d ∧ d ≤ 11) :
      n (loc d (C.tag i.val)) = m (loc d (C.tag i.val)) :=
    ha _ (AuxCatalogue.work.ordinary (F.data (m 5) h.space) hd
      (b := i.val) (mem_sdiff.mp i.property).2)
  refine ⟨l,e,?_,?_,?_,?_,?_⟩
  · intro j
    rw [zero_add,hi j 12 (by decide)]
    exact he.start j
  · intro j
    rw [zero_add,hi j 13 (by decide)]
    exact he.stop j
  · intro i
    rw [zero_add,hc i 9 (by decide)]
    exact he.host i
  · intro i
    rw [hc i 10 (by decide),he.den i]
    exact C.scale
  · intro i
    rw [hc i 10 (by decide),he.den i,hc i 11 (by decide)]
    exact he.offset i

structure Packed (F : Roster C) (m : Mem) : Prop where
  bound : Small B m
  positions : ∃ (l : DSA.Box.Layout C.X C.τ univ F.boxes)
    (e : (F.plan.Label ⊕ Label C.X F.residual.toFinset F.row) ≃ Fin (m 5)),
    Coordinates l C.tag C.w 0 e m

theorem packed (h : Staged F m)
    (ha : Area (AuxCatalogue.work (F.data (m 5) h.space)) m n)
    (ho : ∃ e, AuxCatalogue.Output (F.data (m 5) h.space) n e)
    (hm : Small B n) : Packed F n := by
  obtain ⟨l,e,hl⟩ := ordinary_after h ha
  obtain ⟨g,hu⟩ := ho
  obtain ⟨u,hg⟩ := coordinates_aux hu
  refine ⟨hm,?_⟩
  rw [hu.count]
  exact ⟨l.join u,both e g,hl.join hg⟩

end Frames
end DSA.RAM.Grouping
