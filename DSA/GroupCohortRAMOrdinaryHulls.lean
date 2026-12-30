/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryData

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

open DSA.Box DSA.Box.Ordinary DSA.Machine.Tiny Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ}
    {J S : Finset ι} {xs : List ι} {gs : List (List ι)}
    {P : Plan X τ J S (labels gs)} {tag : ι ↪ ℕ}
    {B s w h n i k : ℕ} {m t : Mem}

variable [Fintype ι] (d : Setup X tag τ gs s w h n B) (hf : Family X τ J S (labels gs))



omit [DecidableEq ι] [Fintype ι] in
theorem left_iff (xs : List ι) (u v : ℚ) :
    (xs.map X.start).foldr min u ≤ v ↔ u ≤ v ∨ ∃ i ∈ xs, X.start i ≤ v := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.foldr_cons,min_le_iff,ih,List.mem_cons];grind

omit [DecidableEq ι] [Fintype ι] in
theorem right_iff (xs : List ι) (u v : ℚ) :
    v < (xs.map X.stop).foldr max u ↔ v < u ∨ ∃ i ∈ xs, v < X.stop i := by
  induction xs with
  | nil => simp
  | cons i xs ih => simp only [List.map_cons,List.foldr_cons,lt_max_iff,ih,List.mem_cons];grind

theorem witness_bounds (P : Plan X τ J S (labels gs)) (C : ↥(labels gs))
    (hu : Input (instanceData d P) m) :
    ∃ i ∈ C.val, X.start i ≤ (h:ℚ)/w ∧ 0 ≤ X.stop i := by
  obtain ⟨i,hi⟩ := P.family.nonempty _ C.property
  let a : ↥(J \ S) := ⟨i,P.family.mem C.property hi⟩
  have hw := d.time
  have ht : Code w ((h:ℚ)/w) h := by unfold Code;field_simp
  have hl : Code w (X.start i) (m (loc 3 (tag i))) := hu.start a
  have hr : Code w (X.stop i) (m (loc 4 (tag i))) := hu.stop a
  exact ⟨i,hi,(hl.le ht hw).mp (hu.starts a),((Code.zero w).le hr hw).mp (Nat.zero_le _)⟩

theorem left_eq (P : Plan X τ J S (labels gs)) (C : ↥(labels gs))
    (hu : Input (instanceData d P) m) :
    (instanceData d P).left (listing P) (ordinal gs C) = (onHulls X).start C.val.toList := by
  have he : (instanceData d P).left (listing P) (ordinal gs C) =
      ((selected gs P (ordinal gs C)).map X.start).foldr min ((h:ℚ)/w) := by
    rw [← block_map,List.map_map]
    rfl
  rw [he]
  obtain ⟨i,hi,hl,_⟩ := witness_bounds d P C hu
  have hn := List.ne_nil_of_mem (Finset.mem_toList.mpr hi)
  have he' (j : ι) : j ∈ selected gs P (ordinal gs C) ↔ j ∈ C.val := by
    rw [← selected_eq P C,List.mem_toFinset]
  have hh (t : ℚ) : ((selected gs P (ordinal gs C)).map X.start).foldr min ((h:ℚ)/w) ≤ t ↔
      (onHulls X).start C.val.toList ≤ t := by
    rw [left_iff,(endpoints_iff _ hn _).1]
    simp only [Finset.mem_toList,he']
    exact or_iff_right_of_imp fun h => ⟨i,hi,hl.trans h⟩
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

theorem right_eq (P : Plan X τ J S (labels gs)) (C : ↥(labels gs))
    (hu : Input (instanceData d P) m) :
    (instanceData d P).right (listing P) (ordinal gs C) = (onHulls X).stop C.val.toList := by
  have he : (instanceData d P).right (listing P) (ordinal gs C) =
      ((selected gs P (ordinal gs C)).map X.stop).foldr max 0 := by
    rw [← block_map,List.map_map]
    rfl
  rw [he]
  obtain ⟨i,hi,_,hr⟩ := witness_bounds d P C hu
  have hn := List.ne_nil_of_mem (Finset.mem_toList.mpr hi)
  have he' (j : ι) : j ∈ selected gs P (ordinal gs C) ↔ j ∈ C.val := by
    rw [← selected_eq P C,List.mem_toFinset]
  have hh (t : ℚ) : t < ((selected gs P (ordinal gs C)).map X.stop).foldr max 0 ↔
      t < (onHulls X).stop C.val.toList := by
    rw [right_iff,(endpoints_iff _ hn _).2]
    simp only [Finset.mem_toList,he']
    exact or_iff_right_of_imp fun h => ⟨i,hi,h.trans_le hr⟩
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((hh _).mp h))
    (le_of_not_gt fun h => lt_irrefl _ ((hh _).mpr h))

end DSA.RAM.Grouping.Catalogue
