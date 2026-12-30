/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRestoreCost
public import DSA.RAMRanks

@[expose] public section

namespace DSA.RAM.Scatter
open Block Finset
open scoped DSA.RAM.Block
variable {n : ℕ} {a : ℕ → ℕ} {v : ℕ → ℤ}

abbrev Records := List (ℕ × ℕ)
def loc (xs : Records) (i : ℕ) := (xs.getD i (0,0)).1
def field (xs : Records) (i : ℕ) : ℤ := (xs.getD i (0,0)).2
def input (xs : Records) := source xs.length (loc xs) (field xs)

variable {xs : Records} {f : ℕ → ℕ}

theorem scatter_perm (hp : xs.Perm ((List.range n).map fun i => (i,f i))) (hf : ∀ i < n, f i < n) :
    let s := runFor restore (input xs) (routing n)
    s.status = .halted ∧ result s = (List.range n).map (fun i => (f i:ℤ)) ∧ s.time ≤ routing n := by
  have hn : xs.length = n := by simpa using hp.length_eq
  have ha (i : ℕ) (hi : i < n) : loc xs i < n ∧ field xs i = (f (loc xs i):ℤ) := by
    have hh := hp.mem_iff.mp (List.getElem_mem (l := xs) (n := i) (by omega))
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hh
    simp only [loc,field,List.getD_eq_getElem xs _ (show i < xs.length by omega),← he]
    exact ⟨List.mem_range.mp hj,trivial⟩
  have hd (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < i) : loc xs j ≠ loc xs i := by
    have he : (xs.map Prod.fst).Perm (List.range n) := by
      have hh := hp.map Prod.fst
      rw [List.map_map] at hh
      change (xs.map Prod.fst).Perm ((List.range n).map id) at hh
      simpa using hh
    have hu := he.nodup_iff.mpr List.nodup_range
    intro h
    apply hj.ne
    apply hu.getElem_inj_iff (hi := by simp; omega) (hj := by simp; omega) |>.mp
    rw [List.getElem_map,List.getElem_map]
    simpa only [loc,List.getD_eq_getElem xs _ (show j < xs.length by omega),
      List.getD_eq_getElem xs _ (show i < xs.length by omega)] using h
  have hs (j : ℕ) (hj : j < n) : ∃ i < n, loc xs i = j ∧ field xs i = (f j:ℤ) := by
    have hh : (j,f j) ∈ xs := hp.mem_iff.mpr (List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩)
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hh
    refine ⟨i,by omega,?_⟩
    simp only [loc,field,List.getD_eq_getElem xs _ hi,he,and_self]
  have hw (i : ℕ) (hi : i < n) : bits (f i) ≤ word n :=
    le_word (n := n) ((hf i hi).le.trans (by omega))
  have hv (i : ℕ) (hi : i < n) : bits (field xs i) ≤ word n := by
    rw [(ha i hi).2]
    exact hw _ (ha i hi).1
  let w := fun i => (f i:ℤ)
  have hl := fuel_le (w := w) hv hw
  obtain ⟨hh,ho,ht⟩ := reorder (w := w) (fun i hi => (ha i hi).1) hd hs
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  have hr' : runFor restore (input xs) (routing n) =
      runFor restore (source n (loc xs) (field xs)) (fuel n (field xs) w) := by
    rw [input,hn,hr,runFor,run_add]
    exact run_absorbed _ _ (by simpa only [runFor] using
      (show (runFor restore (source n (loc xs) (field xs)) (fuel n (field xs) w)).status ≠
        .running by rw [hh]; decide)) _
  dsimp only
  rw [hr']
  exact ⟨hh,ho,ht.trans hl⟩

end DSA.RAM.Scatter
