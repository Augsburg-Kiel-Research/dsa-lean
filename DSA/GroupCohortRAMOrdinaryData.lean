/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryLists

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

open DSA.Box DSA.Box.Ordinary DSA.Machine.Tiny Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ}
    {J S : Finset ι} {xs : List ι} {gs : List (List ι)}
    {P : Plan X τ J S (labels gs)} {tag : ι ↪ ℕ}
    {B s w h n i k : ℕ} {m t : Mem}



noncomputable def selected (gs : List (List ι)) (P : Plan X τ J S (labels gs)) (k : ℕ) :=
  gs.flatten.filter fun i => decide (number P i = k)

theorem selected_eq (P : Plan X τ J S (labels gs)) (C : ↥(labels gs)) :
    (selected gs P (ordinal gs C)).toFinset = C.val := by
  ext i
  simp only [selected,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  have he : i ∈ gs.flatten ↔ i ∈ J \ S := by rw [← family_mem P.family,List.mem_toFinset]
  constructor
  · rintro ⟨hi,h⟩
    let a : ↥(J \ S) := ⟨i,he.mp hi⟩
    apply (P.owner_eq a C).mp
    exact ordinal_inj gs ((number_owner P a).symm.trans h)
  · intro hi
    have hh := P.family.mem C.property hi
    let a : ↥(J \ S) := ⟨i,hh⟩
    exact ⟨he.mpr hh,(number_owner P a).trans
      (congrArg (ordinal gs) ((P.owner_eq a C).mpr hi))⟩

theorem block_map (P : Plan X τ J S (labels gs)) (k : ℕ) :
    ((listing P).filter (fun i => decide (number P i.val = k))).map Subtype.val =
      selected gs P k := by
  rw [selected,← listing_map P,List.filter_map]
  rfl

theorem listing_length (P : Plan X τ J S (labels gs)) :
    (listing P).length = gs.flatten.length :=
  (List.length_map (f := Subtype.val)).symm.trans (congrArg List.length (listing_map P))

variable [Fintype ι]

theorem mass_limit (P : Plan X τ J S (labels gs)) (hp : X.peak ≤ 1) (hn : gs.flatten.Nodup)
    (k : ℕ) :
    mass (restrictTo X (J \ S)) (fun i => number P i.val) (listing P) k ≤ 1 := by
  have he : mass (restrictTo X (J \ S)) (fun i => number P i.val) (listing P) k =
      ((selected gs P k).map X.height).sum := by
    rw [← block_map,List.map_map]
    rfl
  rw [he]
  by_cases hk : (selected gs P k) = []
  · simp [hk]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hk
  obtain ⟨hi,hk⟩ := List.mem_filter.mp hi
  let a : ↥(J \ S) := ⟨i,by rw [← family_mem P.family];exact List.mem_toFinset.mpr hi⟩
  have hh : k = ordinal gs (P.owner a) := (of_decide_eq_true hk).symm.trans (number_owner P a)
  obtain ⟨z,hz⟩ := P.family.pivot _ (P.owner a).property
  apply Cohort.cohort_sum (z := z) (hn.filter _) hp
  intro j hj
  apply hz
  rw [← selected_eq P (P.owner a),← hh]
  exact List.mem_toFinset.mpr hj

structure Setup (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (gs : List (List ι))
    (s w h n B : ℕ) : Prop where
  pos : 0 < τ
  small : τ ≤ 1
  peak : X.peak ≤ 1
  tiny : ∀ i, X.height i ≤ τ^40
  time : 0 < w
  scale : 0 < s
  high : h ≤ B
  count : n ≤ B
  unit : s ≤ B
  limit : ∀ i, tag i < n
  nodup : gs.flatten.Nodup
  sorted : ∀ g ∈ gs, g.Pairwise (fun i j => tag i < tag j)

variable (d : Setup X tag τ gs s w h n B)

def plan (d : Setup X tag τ gs s w h n B) (hf : Family X τ J S (labels gs)) :=
  Stacking.layout tag hf d.pos d.tiny

noncomputable def instanceData (d : Setup X tag τ gs s w h n B)
    (P : Plan X τ J S (labels gs)) : Data ↥(J \ S) B where
  X := restrictTo X _
  tag := Stacking.subtag tag _
  group i := number P i.val
  xs := listing P
  n := n
  k := gs.length
  s := s
  w := w
  h := h
  H := τ^18
  time := d.time
  scale := d.scale
  cap := pow_pos d.pos _
  high := d.high
  count := d.count
  unit := d.unit
  low := pow_le_one₀ d.pos.le d.small
  limit := (listing_length P).le.trans (Cohort.cohort_length d.nodup fun _ _ => d.limit _)
  many := (number_limit P).trans (Cohort.cohort_length d.nodup fun _ _ => d.limit _)
  small i := d.limit i
  group_lt i := (number_owner P i).trans_lt (ordinal_lt gs _)
  sorted := by
    have hh := (number_eq P d.nodup).order d.sorted
    rw [← listing_map P,List.pairwise_map] at hh
    exact hh
  total := mass_limit P d.peak d.nodup

theorem source (P : Plan X τ J S (labels gs)) (hu : Code s (τ^18) (m 0))
    (h₉ : m 9 = h) (h₅₅ : m 55 = gs.length) (h₅₆ : m 56 = gs.flatten.length)
    (hl : ArrayOf m 29 tag gs.flatten) (hg : Cohort.Col m 30 (Cohort.numbers gs 0))
    (ht : ∀ i, Code s (X.height i) (m (loc 2 (tag i))))
    (ha : ∀ i, Code w (X.start i) (m (loc 3 (tag i))))
    (hb : ∀ i, Code w (X.stop i) (m (loc 4 (tag i))))
    (ha' : ∀ i, m (loc 3 (tag i)) ≤ h) (hb' : ∀ i, m (loc 4 (tag i)) ≤ h) :
    Input (instanceData d P) m := by
  refine ⟨hu,h₉,h₅₅,h₅₆.trans (listing_length P).symm,?_,?_,fun i => ht i,fun i => ha i,
    fun i => hb i,fun i => ha' i,fun i => hb' i⟩
  · rw [← listing_map P] at hl
    intro i hi
    have hh := hl i (by rw [List.length_map];exact hi)
    rw [List.getElem_map] at hh
    exact hh
  · rw [← (number_eq P d.nodup).map,← listing_map P,List.map_map] at hg
    intro i hi
    have hh := hg i (by rw [List.length_map];exact hi)
    rw [List.getElem_map] at hh
    exact hh

end DSA.RAM.Grouping.Catalogue
