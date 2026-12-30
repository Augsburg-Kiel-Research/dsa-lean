/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionTapeSpec

/-!
# Lifting the tiny compressor to the nominal instance

The machine works with the restricted family of tiny records. The
comparison transfers allocations of the full family. Restricting the
allocations and identifying their load sums connects the two contracts.
-/

@[expose] public section

namespace DSA.Reduction

open Finset Box Box.Availability Box.Ordinary
open Parameters Machine Machine.SweepTape

variable {ι γ : Type} {X : Instance ι} {Y : Instance γ} {J : Finset ι}
    {τ : ℚ} {h : ↥J → γ} {u : ↥J → ℚ}

def liftLayout (e : Sweep.Expansion (restrictTo X J) Y (1+τ) h u) :
    Box.Layout X τ J Y where
  host := h
  offset := u
  lifetime := e.contain
  within := e.range
  sep := e.sep

theorem liftCompressed [Fintype γ] (hc : Compressed (restrictTo X J) τ univ Y)
    (e : Sweep.Expansion (restrictTo X J) Y (1+τ) h u) : Compressed X τ J Y := by
  classical
  refine ⟨?_,hc.height,⟨liftLayout e⟩,?_,?_,?_⟩
  · simpa only [card_univ,Fintype.card_coe] using hc.count
  · intro b
    obtain ⟨U,_,hs⟩ := hc.spans b
    refine ⟨U.image Subtype.val,?_,?_⟩
    · intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    intro t
    rw [hs]
    constructor
    · rintro ⟨j,hj,ha⟩
      exact ⟨_,mem_image_of_mem _ hj,ha⟩
    · rintro ⟨i,hi,ha⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact ⟨j,hj,ha⟩
  · intro t
    have hh : Y.load t ≤ (restrictTo X J).load t + 6*τ := hc.total t
    rw [load_eq (restrictTo X J)] at hh
    rw [← restrict_load]
    exact hh
  · intro δ _ _ L a o ha ho
    have h' : Allocation (restrictTo X J) L (fun i => a i.val) :=
      ⟨fun i => ha.pos i.val,fun i => ha.total i.val,fun i => ha.allowed i.val⟩
    obtain ⟨b,hb,hb'⟩ := hc.transfer_all h' ho
    refine ⟨b,hb,fun d t => ?_⟩
    rw [← restrict_load]
    exact hb' d t

theorem restricted_peak [Fintype ι] (X : Instance ι) (I : Finset ι) :
    (restrictTo X I).peak ≤ X.peak := by
  apply Instance.peak_le
  intro t
  rw [load_eq]
  exact (restrict_load X I X.height t).le.trans (here_le X I t)

variable {n D : ℕ}

theorem tiny_filter (X : Instance (Fin n)) (D : ℕ) :
    (Machine.rows X).zipIdx.filter (isTiny (tau D)) =
      (ordered (small X D)).map (Boxing.item (restrictTo X (small X D)) (subtag (small X D))) := by
  apply ordered_filter
  intro i
  simp [isTiny,Boxing.item,mem_small,tau,tiny,tinyDen]

theorem rest_filter (X : Instance (Fin n)) (D : ℕ) :
    ((Machine.rows X).zipIdx.filter fun r => !isTiny (tau D) r) =
      (ordered (rest X D)).map (Boxing.item (restrictTo X (rest X D)) (subtag (rest X D))) := by
  apply ordered_filter
  intro i
  simp [isTiny,Boxing.item,mem_rest,tau,tiny,tinyDen]

variable {X : Instance (Fin n)} {bs : List Block}

def singletons (X : Instance (Fin n)) (D : ℕ) :=
  ((Machine.rows X).zipIdx.filter fun r => !isTiny (tau D) r).map singleBlock

def nominalCatalog (l : Box.Layout X (tau D) (small X D) Y)
    (C : Catalog Y (subtag (small X D)) l.host l.offset bs) :
    Catalog (objects X D Y) Fin.valEmbedding (host l) (offset l) (bs ++ singletons X D) where
  ids := C.ids.map .inr ++ (ordered (rest X D)).map .inl
  nodup := List.nodup_append.mpr ⟨C.nodup.map Sum.inr_injective,
    (ordered_nodup _).map Sum.inl_injective,by simp⟩
  all := by
    rintro (i|b)
    · exact List.mem_append_right _ (List.mem_map_of_mem (ordered_all _ i))
    · exact List.mem_append_left _ (List.mem_map_of_mem (C.all b))
  members := Sum.elim (fun i => [(i.val.val,0)]) C.members
  assigned := by
    rintro (i|b) j z
    · change (j,z) ∈ [(i.val.val,(0:ℚ))] ↔ _
      constructor
      · intro hm
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
        have hi := (mem_rest.mp i.property).not_ge
        exact ⟨i,rfl,by simp [host,hi],by simp [offset,hi]⟩
      · rintro ⟨k,rfl,hb,rfl⟩
        by_cases hk : X.height k ≤ tiny D
        · simp [host,hk] at hb
        obtain rfl : (⟨k,mem_rest.mpr (not_le.mp hk)⟩ : ↥(rest X D)) = i := by
          simpa [host,hk] using hb
        simp [offset,hk]
    · change (j,z) ∈ C.members b ↔ _
      rw [C.assigned]
      constructor
      · rintro ⟨i,rfl,rfl,rfl⟩
        have hi := mem_small.mp i.property
        exact ⟨i,rfl,by simp [host,hi],by simp [offset,hi]⟩
      · rintro ⟨i,rfl,hb,rfl⟩
        by_cases hi : X.height i ≤ tiny D
        · exact ⟨⟨i,mem_small.mpr hi⟩,rfl,by simpa [host,hi] using hb,by simp [offset,hi]⟩
        · simp [host,hi] at hb
  contents := by
    rw [singletons,rest_filter,List.map_append,List.map_map,List.map_map,List.map_map]
    congr 1
    exact C.contents

end DSA.Reduction
