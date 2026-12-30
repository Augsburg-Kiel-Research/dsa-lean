/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupDFS
public import DSA.GroupCohortRAMOrdinary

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

theorem ids_in_range (hg : Legal C r A c) :
    ∀ e ∈ (out C r c).1, e.2 ≤ C.R := by
  induction r generalizing c A with
  | zero => simp [out,run]
  | succ r ih =>
    by_cases he : c.todo = []
    · simp [nil_out he]
    obtain ⟨_,hl,hr,_⟩ := hg.fork
    rw [branch_out he]
    intro e h
    rcases List.mem_append.mp h with h|h
    · change e ∈ entries C.X C.tag (C.residual c) (C.table c).row at h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact Nat.le_of_lt_succ (hg.number i (List.mem_append.mpr (.inr hi)))
    · rcases List.mem_append.mp h with h|h
      · exact ih hl e h
      · exact ih hr e h

theorem RootInput.ids (h : RootInput C xs N m)
    (he : (compute C.X C.tag C.τ xs N).out = answer C.X C.tag rs gs f) :
    ∀ i ∈ rs.toFinset, f i ≤ C.R := by
  intro i hi
  apply ids_in_range h.legal (item C.X C.tag i,f i)
  change _ ∈ (compute C.X C.tag C.τ xs N).out.1
  rw [he]
  exact List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩

omit [DecidableEq ι] in
theorem read_entries (hj : Journal (answer C.X C.tag rs gs f) m) :
    m 54 = rs.length ∧ ArrayOf m 27 C.tag rs ∧
    ∀ i (hi : i < rs.length), m (loc 28 i) = f rs[i] := by
  refine ⟨by simpa only [answer,entries,List.length_map] using hj.residual,?_,?_⟩
  · intro j hi
    simpa [markers,answer,entries,item] using hj.first j (by simp [markers,answer,entries,hi])
  · intro j hi
    simpa [placement,answer,entries] using hj.second j (by simp [placement,answer,entries,hi])

omit [DecidableEq ι] in
theorem read_groups (hj : Journal (answer C.X C.tag rs gs f) m) :
    m 55 = gs.length ∧ m 56 = gs.flatten.length ∧ ArrayOf m 29 C.tag gs.flatten ∧
    Cohort.Col m 30 (Cohort.numbers gs 0) := by
  refine ⟨by simpa only [answer,List.length_map] using hj.groups,
    by simpa only [answer,← List.map_flatten,List.length_map] using hj.total,?_,?_⟩
  · intro j hi
    simpa only [members,answer,← List.map_flatten,List.getElem_map,item] using hj.third j
      (by simpa only [members,answer,← List.map_flatten,List.length_map] using hi)
  · have hh := hj.fourth
    unfold numberOf answer at hh
    simp only [numbers_map] at hh
    exact hh

omit [DecidableEq ι] in
theorem group_cost (hf : Fits (answer C.X C.tag rs gs f) 0 C.N) :
    Catalogue.cost gs.length gs.flatten.length ≤ 48*(C.N+1) := by
  have hh := hf.jobs
  rw [Catalogue.amount_answer] at hh
  have hk := hf.groups
  simp only [answer,List.length_map] at hk
  apply le_trans (Catalogue.cost_bound ..)
  omega

end Frames
end DSA.RAM.Grouping
