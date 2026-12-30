/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepCatalog

@[expose] public section

/-!
# Appending the individual objects to the box list

Identifiers always refer to occurrences in the original list. Restriction
to either part preserves their order, even for equal triples.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial
open Finset

variable {n : ℕ} {γ : Type} {X : Instance (Fin n)} {D : ℕ} {H : ℚ}
    {T : Parameters.Trial X D H} {Y : Instance γ}

def subtag (I : Finset (Fin n)) : ↥I ↪ ℕ :=
  ⟨fun i => i.val.val,fun _ _ h => Subtype.ext (Fin.ext h)⟩

def ordered (I : Finset (Fin n)) : List ↥I :=
  I.sort.attachWith (· ∈ I) fun _ h => (mem_sort _).mp h

theorem ordered_nodup (I : Finset (Fin n)) : (ordered I).Nodup :=
  List.nodup_attachWith.mpr (sort_nodup _ _)

theorem ordered_all (I : Finset (Fin n)) (i : ↥I) : i ∈ ordered I :=
  (List.mem_attachWith _ i).mpr ((mem_sort _).mpr i.property)

theorem ordered_filter (I : Finset (Fin n)) (Z : Instance (Fin n))
    {p : Boxing.Item → Bool} (h : ∀ i, p (Boxing.item Z Fin.valEmbedding i) = true ↔ i ∈ I) :
    (rows Z).zipIdx.filter p =
      (ordered I).map (Boxing.item (Box.Ordinary.restrictTo Z I) (subtag I)) := by
  have he : (rows Z).zipIdx = (List.finRange n).map (Boxing.item Z Fin.valEmbedding) := by
    apply List.ext_getElem (by simp [rows])
    intro i hi hj
    simp [rows,Boxing.item]
  have hf : (List.finRange n).filter (p ∘ Boxing.item Z Fin.valEmbedding) = I.sort := by
    apply List.SortedLT.eq_of_mem_iff _ (sortedLT_sort _)
    · intro i
      simp [h]
    · exact List.sortedLT_iff_pairwise.mpr ((List.sortedLT_iff_pairwise.mp
        (List.sortedLT_finRange n)).filter _)
  rw [he,List.filter_map,hf]
  have hv : (ordered I).map Subtype.val = I.sort := by simp [ordered]
  conv_lhs => rw [← hv,List.map_map]
  rfl

variable (T)

abbrev Small := T.tinyJobs T.root
abbrev Big := (Small T)ᶜ

theorem small_iff (i : Fin n) : i ∈ Small T ↔ T.rounded.height i ≤ tau D ^ 40 := by
  have he : tiny D = tau D ^ 40 := by simp [tiny,tinyDen,tau]
  rw [Small,tinyJobs,mem_filter,he,and_iff_right_of_imp]
  intro hi
  rw [T.flexible]
  rw [← he] at hi
  exact hi.trans_lt ((tiny_box T.large).trans_lt (below_coarse T.large))

theorem input_small :
    (rows T.rounded).zipIdx.filter (isTiny (tau D)) =
      (ordered (Small T)).map (Boxing.item (T.tinyFamily T.root) (subtag (Small T))) :=
  ordered_filter (Small T) T.rounded fun i =>
    (decide_eq_true_iff.trans (small_iff T i).symm)

theorem input_big :
    ((rows T.rounded).zipIdx.filter fun r => !isTiny (tau D) r) =
      (ordered (Big T)).map
        (Boxing.item (Box.Ordinary.restrictTo T.rounded (Big T)) (subtag (Big T))) := by
  apply ordered_filter
  intro i
  simp [Big,small_iff,isTiny,Boxing.item]

def combined (Y : Instance γ) :=
  Box.combine Y (Box.Ordinary.restrictTo T.rounded (Big T))

def owner (h : ↥(Small T) → γ) (i : Fin n) : γ ⊕ ↥(Big T) :=
  if hi : i ∈ Small T then .inl (h ⟨i,hi⟩) else .inr ⟨i,mem_compl.mpr hi⟩

def insideOffset (u : ↥(Small T) → ℚ) (i : Fin n) :=
  if hi : i ∈ Small T then u ⟨i,hi⟩ else 0

def individualBlocks :=
  ((rows T.rounded).zipIdx.filter fun r => !isTiny (tau D) r).map singleBlock

variable {T} {h : ↥(Small T) → γ} {u : ↥(Small T) → ℚ} {bs : List Block}

def joinCatalog (C : Catalog Y (subtag (Small T)) h u bs) :
    Catalog (combined T Y) Fin.valEmbedding (owner T h) (insideOffset T u)
      (bs ++ individualBlocks T) where
  ids := C.ids.map .inl ++ (ordered (Big T)).map .inr
  nodup := List.nodup_append.mpr ⟨C.nodup.map Sum.inl_injective,
    (ordered_nodup _).map Sum.inr_injective,by simp⟩
  all := by
    rintro (b|i)
    · exact List.mem_append_left _ (List.mem_map_of_mem (C.all b))
    · exact List.mem_append_right _ (List.mem_map_of_mem (ordered_all _ i))
  members := Sum.elim C.members (fun i => [(i.val.val,0)])
  assigned := by
    rintro (b|i) j z
    · change (j,z) ∈ C.members b ↔ _
      rw [C.assigned]
      constructor
      · rintro ⟨i,rfl,rfl,rfl⟩
        exact ⟨i,rfl,by simp [owner,i.property],by simp [insideOffset,i.property]⟩
      · rintro ⟨i,rfl,hb,rfl⟩
        by_cases hi : i ∈ Small T
        · exact ⟨⟨i,hi⟩,rfl,by simpa [owner,hi] using hb,by simp [insideOffset,hi]⟩
        · simp [owner,hi] at hb
    · change (j,z) ∈ [(i.val.val,(0:ℚ))] ↔ _
      constructor
      · intro hm
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
        have hi := mem_compl.mp i.property
        exact ⟨i,rfl,by simp [owner,hi],by simp [insideOffset,hi]⟩
      · rintro ⟨k,rfl,hb,rfl⟩
        by_cases hk : k ∈ Small T
        · simp [owner,hk] at hb
        · obtain rfl : (⟨k,mem_compl.mpr hk⟩ : ↥(Big T)) = i := by simpa [owner,hk] using hb
          simp [insideOffset,hk]
  contents := by
    rw [individualBlocks,input_big,List.map_append,List.map_map,List.map_map,List.map_map]
    congr 1
    exact C.contents

theorem combined_expansion (e : Sweep.Expansion (T.tinyFamily T.root) Y (1+tau D) h u) :
    Sweep.Expansion T.rounded (combined T Y) (1+tau D) (owner T h) (insideOffset T u) := by
  refine ⟨e.nonneg,?_,?_,?_⟩
  · intro i t ha
    rw [owner]
    split
    · exact e.contain _ t ha
    · exact ha
  · intro i
    by_cases hi : i ∈ Small T
    · simp only [owner,insideOffset,dite_eq_left hi]
      exact e.range _
    · simp only [owner,insideOffset,dite_eq_right hi,zero_add]
      exact ⟨le_rfl,le_mul_of_one_le_left (T.rounded.pos i).le
        (le_add_of_nonneg_right (tau_pos T.large).le)⟩
  · intro i j hn hm he
    by_cases hi : i ∈ Small T <;> by_cases hj : j ∈ Small T <;>
      simp only [owner,insideOffset,hi,hj,↓reduceDIte,Sum.inl.injEq,Sum.inr.injEq,
        reduceCtorEq] at he ⊢
    · exact e.sep _ _ (fun h => hn (congrArg Subtype.val h)) hm he
    · exact False.elim (hn (congrArg Subtype.val he))

end DSA.Machine.SweepTape
