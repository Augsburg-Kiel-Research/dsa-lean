/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTapeSpec

@[expose] public section

/-!
# Exact simulation of the witness tables

Extending and merging the finite records commutes with the corresponding
operations on functions. In arrival order every prefix table is within
the stated padding bound, so no truncation can lose a solution.
-/
namespace DSA.Machine.SweepTape

open DSA.Sweep (Layout)

variable {n m : ℕ} (X : Instance (Fin n)) (G : Layout (Fin n) m) (cap : ℕ)

def candidates (i : Fin n) : List Entry := (List.range (cap+1)).map (entry X G cap i)

def events : List (Fin n) → List Event
  | [] => []
  | i :: is => (candidates X G cap i,is.map (item X)) :: events is

def program (pad : ℕ) (ids : List (Fin n)) : Input :=
  ((pad,bounds G),events X G cap (X.arrivals ids))

theorem witness_cons (i : Fin n) (is : List (Fin n)) (hi : i ∉ is) (x : Fin n → ℕ) (c : ℕ) :
    witness X G cap (i :: is) (Sweep.put x i c) =
      entry X G cap i c :: witness X G cap is x := by
  simp only [witness,List.map_cons,Sweep.put,ite_true]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj))]

theorem extend_eq (i : Fin n) (is : List (Fin n)) (hi : i ∉ is) (x : Fin n → ℕ) :
    extend (bounds G) (candidates X G cap i) (witness X G cap is x) =
    (((List.range (cap+1)).map (Sweep.put x i)).filter
      (Sweep.checkStarts X (G.rules X) cap (i :: is))).map (witness X G cap (i :: is)) := by
  have he : ((candidates X G cap i).map fun c => c :: witness X G cap is x) =
      ((List.range (cap+1)).map (Sweep.put x i)).map (witness X G cap (i :: is)) := by
    simp only [candidates,List.map_map,Function.comp_def,witness_cons X G cap i is hi]
  unfold extend
  rw [he,List.filter_map]
  simp only [Function.comp_def,feasible_eq]

theorem merge_map {α β κ : Type} [DecidableEq κ] (e : α → β)
    (k : α → κ) (l : β → κ) (he : ∀ a, l (e a) = k a) (as : List α) :
    Sweep.merge l (as.map e) = (Sweep.merge k as).map e := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,Sweep.merge,ih,List.map_map,Function.comp_def,he]
    split <;> rfl

theorem step_eq (pad : ℕ) (i : Fin n) (is rest : List (Fin n)) (hi : i ∉ is)
    (hp : (Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
      cap (i :: is) rest).length ≤ pad) :
    step (pad,bounds G)
      ((Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
        cap is (i :: rest)).map (witness X G cap is))
      (candidates X G cap i,rest.map (item X)) =
    (Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
      cap (i :: is) rest).map (witness X G cap (i :: is)) := by
  unfold step
  simp only [List.flatMap_map,extend_eq X G cap i is hi]
  rw [← List.map_flatMap,merge_map _ _ _ (key_eq X G cap (i :: is) rest)]
  exact List.take_of_length_le (by rw [List.length_map]; exact hp)

variable {K pad : ℕ} {ids : List (Fin n)}

theorem simulate (hn : ids.Nodup) (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad)
    (seen rest : List (Fin n)) (hs : X.arrivals ids = seen.reverse ++ rest) :
    (events X G cap rest).foldl (step (pad,bounds G))
      ((Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
        cap seen rest).map (witness X G cap seen)) =
    (Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
      cap (X.arrivals ids).reverse []).map (witness X G cap (X.arrivals ids).reverse) := by
  induction rest generalizing seen with
  | nil =>
    have he : (X.arrivals ids).reverse = seen := by simp [hs]
    rw [he]
    rfl
  | cons i rest ih =>
    have hs' : X.arrivals ids = (i :: seen).reverse ++ rest := by simp [hs]
    have hi : i ∉ seen := by
      have hh := X.arrivals_nodup hn
      rw [hs] at hh
      exact fun ha => (List.nodup_append.mp hh).2.2 i (List.mem_reverse.mpr ha) i (by simp) rfl
    have hh := (X.sweep_table_le (Sweep.starts_local X (G.rules X) cap) hn hs' hk).trans hp
    rw [events,List.foldl_cons,step_eq X G cap pad i seen rest hi hh]
    exact ih _ hs'

theorem run_eq (hn : ids.Nodup) (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad) :
    run (program X G cap pad ids) =
    (Sweep.table (Sweep.touches X.Meet) (Sweep.checkStarts X (G.rules X) cap)
      cap (X.arrivals ids).reverse []).map (witness X G cap (X.arrivals ids).reverse) :=
  simulate X G cap hn hk hp [] _ rfl

theorem result_eq (hn : ids.Nodup) (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad) :
    (run (program X G cap pad ids)).head? =
    (Sweep.assign X (G.rules X) cap ids).map (witness X G cap (X.arrivals ids).reverse) := by
  rw [run_eq X G cap hn hk hp,List.head?_map]
  rfl

theorem accepts_iff (hn : ids.Nodup) (hall : ∀ i, i ∈ ids)
    (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad) :
    (∃ w, (run (program X G cap pad ids)).head? = some w) ↔
      ∃ x, G.Admissible X cap x := by
  rw [result_eq X G cap hn hk hp,← G.search_iff X cap hn hall]
  simp [Option.map_eq_some_iff]

end DSA.Machine.SweepTape
