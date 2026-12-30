/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveTrialRelease

/-!
# Available space in a destination cell

Take any subset of the active ranked requests which are still at home.
In each cell remove the entire envelopes of the home requests it contains.
The remaining atoms fit beside the home load, and all deposits from steps
which tested these requests lie among the remaining atoms.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (home : Finset (Ranked ι)) (c : Address.Cell D)

def localJobs := home.filter fun q => T.strip y q.label ⊆ (T.mesh y).fiber c.1.val c.2.val

def homeAtoms := (T.localJobs y home c).biUnion fun q => T.strip y q.label

def freeAtoms := (T.mesh y).fiber c.1.val c.2.val \ T.homeAtoms y home c

def freeBit (x : T.Atom y) := decide (x ∈ T.freeAtoms y home c)

def homeMass := ∑ q ∈ T.localJobs y home c, T.rounded.height q.label

theorem home_subset : T.homeAtoms y home c ⊆ (T.mesh y).fiber c.1.val c.2.val := by
  intro x hx
  obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hq).2 hx

variable {T y home} {t : ℚ} {σ : Stops D} {a : T.State y} {d : ℕ}

theorem Witness.local_capacity (h : T.Witness y) (hh : home ⊆ T.rankedAt T.root t) :
    T.homeMass y home c +
      (∑ x, if T.freeBit y home c x then (T.mesh y).mass x else 0) ≤ Address.cellWidth c := by
  have hd : Set.PairwiseDisjoint (↑(T.localJobs y home c)) (fun q : Ranked ι => T.strip y q.label) := by
    intro q hq r hr he
    exact h.ranked_apart (hh (mem_filter.mp hq).1) (hh (mem_filter.mp hr).1) he
  have hl : T.homeMass y home c ≤ Demand.width (T.mesh y).mass (T.homeAtoms y home c) := by
    rw [homeAtoms,Demand.width,sum_biUnion hd]
    exact sum_le_sum fun q _ => h.size_le q.label
  apply (add_le_add hl le_rfl).trans
  have eq : (univ.filter fun x => T.freeBit y home c x) = T.freeAtoms y home c := by
    ext x; simp [freeBit]
  rw [← sum_filter,eq,freeAtoms,Demand.width,add_comm,
    sum_sdiff (T.home_subset y home c)]
  exact ((T.mesh y).fiber_width c).le

variable {c}

theorem deposit_available (ht : σ.covers t) (hh : home ⊆ T.rankedAt T.root t)
    (hn : ∀ q ∈ home, d ≤ q.depth → T.claim y d σ a q = none)
    {x : T.Atom y} (hx : T.deposit y d σ a x = some c) : T.freeBit y home c x := by
  apply decide_eq_true
  refine mem_sdiff.mpr ⟨(deposit_location hx).2,?_⟩
  intro hm
  obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hm
  have h := (mem_filter.mp hq).1
  exact avoids_deposit ht hx (hh h) (hn q h) hxq

/-- A cell with any home request in it has a point outside every
simultaneously active large envelope. -/
theorem Witness.home_free (h : T.Witness y) (hh : home ⊆ T.rankedAt T.root t)
    (hn : (T.localJobs y home c).Nonempty) : T.FreePoint y t c := by
  obtain ⟨q,hq⟩ := hn
  obtain ⟨hm,hsub⟩ := mem_filter.mp hq
  have hq : (T.strip y q.label).Nonempty := by
    by_contra ht
    have hh := h.width q.label
    rw [not_nonempty_iff_eq_empty.mp ht,Demand.width,sum_empty] at hh
    exact (T.envelopes.pos _).ne hh
  obtain ⟨x,hx⟩ := hq
  have he := hsub hx
  rw [(T.mesh y).fiber_eq] at he
  obtain ⟨hl,hr⟩ := (T.mesh y).mem_segment.mp he
  exact h.free_home (hh hm) hl hr ((T.mem_strip y).mp hx).1 ((T.mem_strip y).mp hx).2

end DSA.Parameters.Trial
