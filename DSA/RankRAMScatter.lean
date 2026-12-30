/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMLayout

@[expose] public section

/-!
# Routing the rank stream into the original order

The first stage appends the scan to a verified sorting block. Its
output feeds the compiled scatter and write-back program word for word.
Both bounds include compilation and branch costs.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}

theorem rank_bits (v : Key) (n i : ℕ) : bits (rankZ v n i) ≤ Scatter.word n :=
  Scatter.le_word ((rank_bound v n i).trans (by omega))

def routed (n : ℕ) (I : Input) := runFor Scatter.restore I (Scatter.routing n)

theorem restore_spec {xs : List ℕ} (h : xs.Perm (List.range n))
    (he : I = Scatter.source n (lookup xs) (amounts v n xs)) :
    let s := routed n I
    s.status = .halted ∧ result s = (List.range n).map (rankZ v n) ∧ s.time ≤ Scatter.routing n := by
  obtain ⟨ha,hd,hs⟩ := addresses h
  have hh (j : ℕ) (hj : j < n) :
      ∃ i < n, lookup xs i = j ∧ amounts v n xs i = rankZ v n j := by
    obtain ⟨i,hi,hi'⟩ := hs j hj
    exact ⟨i,hi,hi',congrArg (rankZ v n) hi'⟩
  have hr := Scatter.reorder ha hd hh
  rw [← he] at hr
  obtain ⟨hz,ho,ht⟩ := hr
  have hb : Scatter.fuel n (amounts v n xs) (rankZ v n) ≤ Scatter.routing n :=
    Scatter.fuel_le (fun _ _ => rank_bits _ _ _) (fun _ _ => rank_bits _ _ _)
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hb
  have he' : routed n I = runFor Scatter.restore I (Scatter.fuel n (amounts v n xs) (rankZ v n)) := by
    rw [routed,ha,runFor,run_add]
    exact run_absorbed _ _ (by change (runFor Scatter.restore _ _).status ≠ _;simp [hz]) _
  dsimp only
  rw [he']
  exact ⟨hz,ho,ht.trans hb⟩

theorem scan_restore (hp : Packed I v N) (hs : Sorted v x N) (hn : n ≤ N)
    (h : Initial x N n s) :
    ∃ t, Exec I block s t (expense N (volume v x N)) ∧
      let z := routed n t.out.reverse.toArray
      z.status = .halted ∧ result z = (List.range n).map (rankZ v n) ∧ z.time ≤ Scatter.routing n := by
  obtain ⟨t,he,ht,hp',_⟩ := interleaved hp hs hn h
  exact ⟨t,he,restore_spec hp' ht⟩

/-- Composition with any block implementing the sort. Applying the scan
only requires a sorted permutation in memory and the five initial registers. -/
theorem compose {b : Cmd} {c : ℕ} (hp : Packed I v N) (hs : Sorted v x N)
    (hn : n ≤ N) (h : Initial x N n s) (hb : Exec I b {} s c) :
    let m := timeBound (b ▷ block) (c + expense N (volume v x N))
    let u := runFor (b ▷ block).program I m
    let z := routed n (result u).toArray
    u.status = .halted ∧ z.status = .halted ∧ result z = (List.range n).map (rankZ v n) ∧
      u.time + z.time ≤ m + Scatter.routing n := by
  obtain ⟨t,he,hz,ho,ht⟩ := scan_restore hp hs hn h
  obtain ⟨hu,hu',hv⟩ := executes (hb.seq he)
  dsimp only
  rw [hu']
  exact ⟨hu,hz,ho,Nat.add_le_add hv ht⟩

end DSA.RAM.Sorting.Ranks
