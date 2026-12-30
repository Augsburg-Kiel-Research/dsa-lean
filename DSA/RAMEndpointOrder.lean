/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRouting

@[expose] public section

namespace DSA.RAM.Scatter
open Block Finset
open scoped DSA.RAM.Block
variable {n : ℕ} {a : ℕ → ℕ} {v : ℕ → ℤ}

variable {α : Type} [Fintype α] [DecidableEq α] (e : α ≃ Fin n) (key : α → ℚ)

def enumeration := (List.finRange n).map e.symm
def tagged := (Network.rankRecords key (enumeration e)).map fun p => ((e p.1).val,p.2)
def answer (j : ℕ) := if h : j < n then Near.rank key (e.symm ⟨j,h⟩) else 0

theorem tagged_perm :
    (tagged e key).Perm ((List.range n).map fun i => (i,answer e key i)) := by
  have hn : (enumeration e).Nodup := (List.nodup_finRange n).map e.symm.injective
  have hc : ∀ i, i ∈ enumeration e :=
    fun i => List.mem_map.mpr ⟨e i,List.mem_finRange _,e.symm_apply_apply _⟩
  apply (List.Perm.map (fun p => ((e p.1).val,p.2)) (Network.rank_records key hn hc)).trans
  apply List.Perm.of_eq
  simp only [enumeration,List.map_map]
  apply List.ext_getElem
  · simp
  intro i hi _
  have hl : i < n := by simpa using hi
  simp [answer,hl]

theorem rank_routed :
    let s := runFor restore (input (tagged e key)) (routing n)
    s.status = .halted ∧ result s = List.ofFn (fun j => (Near.rank key (e.symm j):ℤ)) ∧
      s.time ≤ routing n := by
  have h (i : ℕ) (hi : i < n) : answer e key i < n := by
    have hh := Near.rank_lt key (e.symm ⟨i,hi⟩)
    rw [Fintype.card_congr e,Fintype.card_fin] at hh
    simpa [answer,hi] using hh
  have he : (List.range n).map (fun i => (answer e key i:ℤ)) =
      List.ofFn (fun j => (Near.rank key (e.symm j):ℤ)) := by
    apply List.ext_getElem
    · simp
    intro i hi _
    have hl : i < n := by simpa using hi
    simp [answer,hl]
  have hs := scatter_perm (tagged_perm e key) h
  dsimp only at hs
  rw [he] at hs
  exact hs

theorem endpoints (X : Instance (Fin n)) :
    let e : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
    let s := runFor restore (input (tagged e (Near.ends X))) (routing (n+n))
    s.status = .halted ∧ result s = List.ofFn (fun j =>
      (Near.rank (Near.ends X) (e.symm j):ℤ)) ∧ s.time ≤ routing (n+n) :=
  rank_routed finSumFinEquiv (Near.ends X)

end DSA.RAM.Scatter
