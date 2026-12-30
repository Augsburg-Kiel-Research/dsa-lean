/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMRows

@[expose] public section

namespace DSA.RAM.Exact

/-! The input is a chronological list of events, with departures
before arrivals at equal times. The condition used below only
compares starts with stops, so equal starts and equal stops may
be permuted freely. -/

open Finset

abbrev Events (n : ℕ) := Fin (2*n) ≃ Fin n × Bool

namespace Events

variable {n K r : ℕ} {X : Instance (Fin n)} {h : Fin n → ℕ} (e : Events n)
    (i j : Fin n)

def rank (b : Bool) := (e.symm (i,b)).val
def Sorted (X : Instance (Fin n)) : Prop :=
  ∀ i j, X.start i < X.stop j ↔ rank e i true < rank e j false

def Live (r : ℕ) (i : Fin n) := rank e i true < r ∧ r ≤ rank e i false

instance (r : ℕ) (i : Fin n) : Decidable (Live e r i) := by unfold Live;infer_instance

def active (r : ℕ) := univ.filter (Live e r)

variable {e i j}

theorem mem : i ∈ active e r ↔ Live e r i := by simp [active]

theorem rank_lt (e : Events n) (i : Fin n) (b : Bool) : rank e i b < 2*n :=
  (e.symm (i,b)).isLt

theorem Sorted.valid (u : Sorted e X) (i : Fin n) :
    rank e i true < rank e i false := (u i i).mp (X.valid i)

theorem Sorted.start (u : Sorted e X) (i : Fin n) : Live e (rank e i true+1) i :=
  ⟨by omega,u.valid _⟩

theorem Sorted.meet (u : Sorted e X) :
    X.Meet i j ↔ ∃ r ≤ 2*n, Live e r i ∧ Live e r j := by
  rw [Instance.Meet,u,u]
  have := u.valid i
  have := u.valid j
  have := rank_lt e i false
  constructor
  · intro hm
    exact ⟨max (rank e i true) (rank e j true)+1,by omega,by unfold Live;omega,by unfold Live;omega⟩
  rintro ⟨r,_,hi,hj⟩
  unfold Live at *
  omega

theorem Sorted.load (u : Sorted e X) (g : X.Integral h) (hk : X.peak ≤ K) (hr : r ≤ 2*n) :
    (active e r).card ≤ K := by
  by_cases hv : (active e r).Nonempty
  · obtain ⟨j,hj,hl⟩ := exists_max_image _ X.start hv
    refine le_trans (card_le_card ?_) (X.card_live_le g.unit hk (X.start j))
    intro i hi
    have hm : X.Meet j i := u.meet.mpr ⟨r,hr,mem.mp hj,mem.mp hi⟩
    exact X.mem_live.mpr ⟨hl _ hi,hm.1⟩
  simp [not_nonempty_iff_eq_empty.mp hv]

theorem event_iff {b : Bool} (hr : r < 2*n) :
    rank e i b = r ↔ e ⟨r,hr⟩ = (i,b) := by
  rw [← e.eq_symm_apply]
  exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩

theorem Sorted.arrival (u : Sorted e X) {hr : r < 2*n} (he : e ⟨r,hr⟩ = (i,true)) :
    ¬ Live e r i ∧ ∀ j, Live e (r+1) j ↔ j = i ∨ Live e r j := by
  have hi := (event_iff hr).mpr he
  refine ⟨by unfold Live;omega,?_⟩
  intro j
  have hf : rank e j false ≠ r := by
    intro hh
    have := he.symm.trans ((event_iff hr).mp hh)
    simp at this
  by_cases hj : j = i
  · subst j
    have := u.valid i
    unfold Live
    omega
  have hn : rank e j true ≠ r := by
    intro hh
    exact hj (congrArg Prod.fst (((event_iff hr).mp hh).symm.trans he))
  unfold Live
  omega

theorem Sorted.departure (u : Sorted e X) {hr : r < 2*n} (he : e ⟨r,hr⟩ = (i,false)) :
    Live e r i ∧ ∀ j, Live e (r+1) j ↔ j ≠ i ∧ Live e r j := by
  have hi := (event_iff hr).mpr he
  have hh := u.valid i
  refine ⟨by unfold Live;omega,?_⟩
  intro j
  have hf : rank e j true ≠ r := by
    intro hh
    have := he.symm.trans ((event_iff hr).mp hh)
    simp at this
  by_cases hj : j = i
  · subst j
    unfold Live
    omega
  have hn : rank e j false ≠ r := by
    intro hh
    exact hj (congrArg Prod.fst (((event_iff hr).mp hh).symm.trans he))
  unfold Live
  omega

end Events

end DSA.RAM.Exact
