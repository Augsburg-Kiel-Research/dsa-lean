/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupRoster
public import DSA.GroupCohortRAMAuxInterface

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

structure Stable (N : ℕ) (m n : Mem) : Prop where
  jobs : n 10 = m 10
  reg : ∀ i, 60 ≤ i → i ≤ 65 → n i = m i
  col : ∀ d, protectedCol d → ∀ i < N, n (loc d i) = m (loc d i)

theorem Stable.trans (h : Stable N m n) (p : Stable N n v) : Stable N m v :=
  ⟨p.jobs.trans h.jobs,fun j a b => (p.reg j a b).trans (h.reg j a b),
    fun d hd i hi => (p.col d hd i hi).trans (h.col d hd i hi)⟩

theorem Fixed.stable (h : Fixed N R x m n) : Stable N m n :=
  ⟨h.reg _ (.inl (by unfold constants;decide)),fun _ a b => h.reg _ (.inr (.inr ⟨a,b⟩)),h.col⟩

theorem catalogue_stable (h : Area (Catalogue.work N) m n) : Stable N m n :=
  ⟨h _ (Catalogue.work.reg _ (by decide) (by decide) (by decide)),
    fun _ _ _ => h _ (Catalogue.work.reg _ (by omega) (by omega) (by omega)),
    fun _ hd _ _ => h _ (Catalogue.work.col _ (by unfold protectedCol at hd;omega)
      (by unfold protectedCol at hd;omega) _)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem auxiliary_stable {D : AuxCatalogue.Data ι B}
    (h : Area (AuxCatalogue.work D) m n) : Stable D.n m n :=
  ⟨h _ (AuxCatalogue.work.reg _ (by decide) (by decide) (by decide)),
    fun _ a b => h _ (AuxCatalogue.work.reg _ (by omega) (by omega) (.inr (.inl ⟨a,b⟩))),
    fun _ hd _ hi => h _ (AuxCatalogue.work.col _ (by unfold protectedCol at hd;omega)
      (by unfold protectedCol at hd;omega) hi)⟩

def stage := group ▷ Catalogue.catalogue
def stageTime (C : Config ι B) := total C + 48*(C.N+1)

structure Staged (F : Roster C) (m : Mem) : Prop where
  ordinary : ∃ e, Catalogue.Output F.plan C.tag C.s C.w C.small.pos m e
  space : m 5 + F.residual.length ≤ C.N
  aux : AuxCatalogue.Input (F.data (m 5) space) m
  fresh : AuxCatalogue.Fresh B m
  bound : Small B m

theorem stage_spec (h : RootInput C xs N m) (hv : Exact.Valid B I)
    (hk : AuxCatalogue.U C.R C.H ≤ B) :
    ∃ n, Runs B I stage m n (stageTime C) ∧ Stable C.N m n ∧
      ∃ F : Roster C, Staged F n := by
  obtain ⟨v,hv',ha,he,hf⟩ := dfs_spec h hv
  obtain ⟨_,_,rs,gs,r,z,heq,hr,hd,hu,ht⟩ := compute_spec C.tag C.small h.nodup h.covers h.range
  rw [heq] at he hf
  have hi := he.inputs
  have hs : C.s ≤ B := hi.scale ▸ he.bound 8
  have hh : C.H ≤ B := hi.horizon ▸ he.bound 9
  have hb : afterTmp C.N C.R ≤ B := he.base ▸ he.bound 58
  have d := Catalogue.setup_of_compute C.small hu C.tags h.order hd r heq C.scale C.unit hh C.count hs
  obtain ⟨h55,h56,hl,hg⟩ := read_groups he.output
  obtain ⟨n,hn,hw,e,ho⟩ := Catalogue.spec d hu I hi.capacity hi.scale hi.horizon h55 h56
    hl hg hi.height hi.start hi.stop hi.first hi.limit
  have hp := hv'.seq hn
  let F : Roster C := ⟨rs,gs,r,Stacking.layout C.tag hu C.small.pos C.small.tiny,
    ⟨z,ht⟩,hr,h.ids heq,hb,hs,hk⟩
  have hm := AuxCatalogue.room ho hr C.tags
  refine ⟨n,hp.weaken (Nat.add_le_add_left (group_cost hf) _),
    ha.stable.trans (catalogue_stable hw),F,⟨e,ho⟩,hm,F.source he.output hi hw hm,?_,
    remains_small hn hv he.bound⟩
  intro i hj
  have hs' := (basePtr_lower C.N C.R).trans (show basePtr C.N C.R ≤ afterTmp C.N C.R
    from Nat.le_add_right ..)
  exact (hw _ (Catalogue.work.after (hs'.trans (hb.trans hj)))).trans (he.free i hj)

end Frames
end DSA.RAM.Grouping
