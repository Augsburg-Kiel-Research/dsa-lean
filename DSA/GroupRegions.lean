/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupZone

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ} {f mass : ℕ → ℚ}

def noCol (_ : ℕ) := False
def cutRegs (i : ℕ) := 35 ≤ i ∧ i ≤ 40
def routeRegs (i : ℕ) := i = 13 ∨ i = 41 ∨ i = 42 ∨ i = 44 ∨ i = 45
def routeCols (d : ℕ) := d = 6 ∨ d = 17 ∨ d = 18
def rankRegs (i : ℕ) := i = 5 ∨ (14 ≤ i ∧ i < 30) ∨ (97 ≤ i ∧ i < 102)
def rankCols (d : ℕ) := d = 5 ∨ (7 ≤ d ∧ d ≤ 11)
def fitRegs (i : ℕ) := (1 ≤ i ∧ i ≤ 4) ∨ i = 6 ∨ i = 51
def fitCols (d : ℕ) := d ≤ 1
def sendRegs (i : ℕ) := i = 41 ∨ i = 42 ∨ (46 ≤ i ∧ i ≤ 51)
def sendCols (d : ℕ) := (19 ≤ d ∧ d ≤ 23) ∨ d = 25 ∨ d = 26

theorem cut_region (N R : ℕ) (h : Writes 35 40 m n) :
    Preserves N R cutRegs noCol m n := by
  intro i hi
  apply h
  by_contra he
  exact hi (.inl ⟨by omega,by unfold cutRegs;omega⟩)

theorem route_region (R : ℕ) (h : Area (RouteArea k) m n) (hk : k ≤ N) :
    Preserves N R routeRegs routeCols m n := by
  have hh : k ≤ slots N R := by unfold slots;omega
  refine Area.mono h ?_
  rintro i (h|h|h) <;> exact Zone.pass h (by decide) (by unfold routeCols;decide)
    (by decide) (by unfold routeRegs;decide) (by unfold routeRegs;decide)
    (by unfold routeRegs;decide) hh

theorem cohort_region (h : Area (Cohort.work N (basePtr N R)) m n) :
    Preserves N R rankRegs rankCols m n := by
  refine Area.mono h ?_
  rintro i (e|e|e|e|⟨d,j,hd,hq,hj,he⟩)
  · exact .inl ⟨by omega,.inl e⟩
  · exact .inl ⟨by omega,.inr (.inl e)⟩
  · exact .inl ⟨by omega,.inr (.inr e)⟩
  · exact .inr (.inr e)
  · refine .inr (.inl ⟨d,hd,?_,j,small_slot hj _,he⟩)
    unfold Cohort.tmp Cohort.geom Cohort.results at hq
    unfold rankCols
    omega

theorem stack_region (h : Area (StackArea R N) m n) : Preserves N R fitRegs fitCols m n := by
  refine Area.mono h ?_
  intro i hi
  by_cases hr : fitRegs i
  · exact .inl ⟨by unfold fitRegs at hr;omega,hr⟩
  unfold fitRegs at hr
  rcases hi with h|h
  · omega
  by_contra hzone
  apply h
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro j hj he
    exact hzone (.inr (.inl ⟨0,by decide,by unfold fitCols;decide,j,row_slot hj _,he⟩))
  · intro j hj he
    exact hzone (.inr (.inl ⟨1,by decide,by unfold fitCols;decide,j,small_slot hj _,he⟩))

theorem send_region (h : Area (Sent (R+1) k) m n) (hk : k ≤ N) :
    Preserves N R sendRegs sendCols m n := by
  have hh : k ≤ slots N R := by unfold slots;omega
  refine Area.mono h ?_
  rintro i (h|h|h)
  · rcases h with rfl|rfl|⟨j,hj,e⟩
    · exact .inl ⟨by decide,by unfold sendRegs;decide⟩
    · exact .inl ⟨by decide,by unfold sendRegs;decide⟩
    · exact .inr (.inl ⟨19,by decide,by unfold sendCols;decide,j,hj.trans_le hh,e⟩)
  · rcases h with h|h|h|h <;> exact Zone.pass h (by decide) (by unfold sendCols;decide)
      (by decide) (by unfold sendRegs;decide) (by unfold sendRegs;decide)
      (by unfold sendRegs;decide) hh
  · rcases h with (rfl|⟨j,hj,e⟩)|(rfl|⟨j,hj,e⟩)
    · exact .inl ⟨by decide,by unfold sendRegs;decide⟩
    · exact .inr (.inl ⟨25,by decide,by unfold sendCols;decide,j,row_slot hj.le _,e⟩)
    · exact .inl ⟨by decide,by unfold sendRegs;decide⟩
    · exact .inr (.inl ⟨26,by decide,by unfold sendCols;decide,j,row_slot hj.le _,e⟩)

end DSA.RAM.Grouping
