/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupReadback
public import DSA.GroupCohortRAMAuxSpec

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

/-- The ordinary and residual outputs refer to the same partition.
The second phase must start numbering its boxes at the *actual* number
of ordinary boxes, which can differ from the number of groups. -/
structure Roster (C : Config ι B) where
  residual : List ι
  groups : List (List ι)
  row : ι → ℕ
  plan : DSA.Box.Ordinary.Plan C.X C.τ univ residual.toFinset (labels groups)
  trace : ∃ f, Root C.X C.τ residual.toFinset row f
  unique : residual.Nodup
  bound : ∀ i ∈ residual.toFinset, row i ≤ C.R
  memory : afterTmp C.N C.R ≤ B
  heights : C.s ≤ B
  keys : AuxCatalogue.U C.R C.H ≤ B

variable {F : Roster C}
def Roster.data (F : Roster C) (k : ℕ) (hk : k+F.residual.length ≤ C.N) :
    AuxCatalogue.Data ι B :=
  ⟨C.X,C.tag,F.residual.toFinset,F.residual,F.row,C.N,k,C.R,C.s,C.w,C.H,
    basePtr C.N C.R,C.τ,C.small.pos,C.small.small.trans (by norm_num),
    C.scale,C.unit,C.tags,fun _ => List.mem_toFinset.symm,F.bound,F.unique,hk,
    basePtr_lower ..,F.memory,C.count,F.heights,F.keys⟩

noncomputable def Roster.boxes (F : Roster C) :=
  DSA.Box.combine (F.plan.boxes C.small.pos) (intervals C.X F.residual.toFinset F.row C.small.pos)

theorem Roster.compressed (F : Roster C) : DSA.Box.Compressed C.X C.τ univ F.boxes := by
  obtain ⟨_,h⟩ := F.trace
  exact computed C.small.pos C.small.small C.small.peak C.small.tiny _ h

theorem Roster.source (F : Roster C) (hj : Journal (answer C.X C.tag F.residual F.groups F.row) m)
    (hi : InputFields C m) (ha : Area (Catalogue.work C.N) m n)
    (hk : n 5 + F.residual.length ≤ C.N) :
    AuxCatalogue.Input (F.data (n 5) hk) n := by
  have reg (j : ℕ) (h : j < 128) (h' : j ≠ 5) (h'' : j < 11 ∨ 16 < j) :=
    ha _ (Catalogue.work.reg _ h h' h'')
  have col (d : ℕ) (h : d < 32) (h' : d < 5 ∨ 14 < d) (i : ℕ) :=
    ha _ (Catalogue.work.col _ h h' i)
  obtain ⟨hc,hl,hr⟩ := read_entries hj
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_,?_⟩
  · rw [reg 0 (by decide) (by decide) (by decide)];exact hi.capacity
  · exact (reg 8 (by decide) (by decide) (by decide)).trans hi.scale
  · exact (reg 9 (by decide) (by decide) (by decide)).trans hi.horizon
  · exact (reg 10 (by decide) (by decide) (by decide)).trans hi.count
  · exact (reg 96 (by decide) (by decide) (by decide)).trans hi.base
  · intro i
    rw [col 3 (by decide) (by decide)];exact hi.start i
  · intro i
    rw [col 4 (by decide) (by decide)];exact hi.stop i
  · intro i
    rw [col 2 (by decide) (by decide)];exact hi.height i
  · intro i
    rw [col 4 (by decide) (by decide)];exact hi.limit i
  · exact (reg 52 (by decide) (by decide) (by decide)).trans hi.rows
  · exact (reg 54 (by decide) (by decide) (by decide)).trans hc
  · exact fun i he => (col 27 (by decide) (by decide) _).trans (hl i he)
  · exact fun i he => (col 28 (by decide) (by decide) _).trans (hr i he)

end Frames
end DSA.RAM.Grouping
