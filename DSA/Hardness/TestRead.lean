/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.TestControl
public import DSA.Hardness.TestSwitch
public import DSA.Hardness.Measurements
public import DSA.Hardness.Routing

@[expose] public section

/-!
# The matching test in separate rooms

The ranks used here are those of the live jobs, including at the
two different times used to check opposite inequalities for a bit.
In particular, no preassigned matching or lock data are required.
-/

namespace DSA.Hardness.Tests
open Ranks

variable {m q U L : ℕ} {Room : Type} {v W : Fin 3 → Fin m → Fin q}

namespace History
variable {h : History m Room} (d : h.Control U L v W)

def item (h : History m Room) (L : ℕ) := h.x (4*L) 1

def position (h : History m Room) (L : ℕ) (g : Fin 3) := h.x (beginAt L g+4*L) 2

include d

theorem Control.agree (hq : q ≤ m) (hL : m ≤ 2^L) (g : Fin 3) (r : Room) :
    v g (h.item L r) = W g (h.position L g r) := by
  have bd (x : Fin q) := x.isLt.trans_le (hq.trans hL)
  have both (j : ℕ) (hj : j < L) :
      digit (v g (h.item L r)).val (L-(j+1)) =
      digit (W g (h.position L g r)).val (L-(j+1)) := by
    obtain ⟨hl,hr⟩ := limits L g
    let t := beginAt L g + 4*L + 8*j
    have same (u : ℕ) (hu : t ≤ u) (hv : u ≤ t+6) :
        h.x u 1 r = h.item L r ∧ h.x u 2 r = h.position L g r := by
      unfold t at *
      exact ⟨(d.triple r u (by omega) (by omega)).1,
        (d.coord g r u (by omega) (by omega)).1⟩
    have one := same (t+2) (by omega) (by omega)
    have two := same (t+6) (by omega) (by omega)
    obtain ⟨le,ge⟩ := d.reports g j hj r
    unfold t at one two
    rw [one.1,one.2] at le
    rw [two.1,two.2] at ge
    exact le_antisymm le ge
  exact Fin.ext (coordinate_eq (bd _) (bd _) (fun j hj => (both j hj).le)
    (fun j hj => (both j hj).ge))

theorem Control.marked (g : Fin 3) (r : Room) :
    (h.position L g r).val < q ↔ (h.position L 0 r).val < q := by
  have adj (i : Fin 2) :
      (h.position L i.succ r).val < q ↔ (h.position L i.castSucc r).val < q := by
    have next := d.part i.succ
    have lock := d.coord i.succ
    unfold position
    rw [begin_next] at lock next ⊢
    exact switch_eq (d.part i.castSucc) (d.change i) next (d.coord i.castSucc) lock r
  fin_cases g
  · exact Iff.rfl
  · exact adj 0
  · exact (adj 1).trans (adj 0)

theorem Control.extract [Fintype Room] (hq : q ≤ m) (hL : m ≤ 2^L)
    (hw : ∀ g p, p.val < q → (W g p).val = p.val) :
    Fintype.card Room ≤ m ∧ ∃ M : Finset (Fin m),
      (∀ g, Set.InjOn (v g) ↑M) ∧ q - (m - Fintype.card Room) ≤ M.card := by
  refine Ranks.extract (i := h.item L) (s := h.position L) hq
    (d.all.injective _ ?_ _) (fun g => d.all.injective _ ?_ _) hw
    (d.agree hq hL) d.marked
  · rw [length_program];omega
  · have := limits L g
    rw [length_program];omega

end History

/-- For any assignment of requests to rooms, a matching misses at most
as many values as the number of missing or irregular rooms. -/
theorem program_reads (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W)
    (hm : 0 < m) (hu : 6 ≤ U) :
    (compile_prepared (program v W L) q U hm hu).checks.Reads v := by
  intro Room _ f hf
  obtain ⟨reading⟩ := (compile_prepared (program v W L) q U hm hu).reading hf
  obtain ⟨h,run⟩ := history _ _ _ hm hu reading
  exact (History.control hu hL run).extract hq hL hw.start

end DSA.Hardness.Tests
