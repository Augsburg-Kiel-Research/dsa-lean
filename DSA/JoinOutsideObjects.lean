/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOutsideScale

@[expose] public section

/-!
# Numbering the virtual instance

Keep the original rows at the central slot and add one row per
outside box. Even labels are reserved for the original rows and
odd labels for boxes. Labels need only be injective.
-/

namespace DSA.Join.Pivot.Outside
open Machine Finset Box Box.Algorithm
open Machine.Boxing (Item item)
open Machine.Boxing.Layers (Cells encode label labels owner container)
open Box.Fine (pointwise height chooseOrder excess)
open Sparse
open scoped Classical

def fixed (i : Item) : Item := (i.1,2*i.2)

def raised (B : ℚ) (i : Item) : Item := ((i.1.1,i.1.2.1,B),2*i.2+1)

def objects (B : ℚ) (ds : List Item) (gs : Cells) :=
  ds.map fixed ++ (labels gs).map (raised B)

def parent (t B : ℚ) (gs : Cells) (i : Item) :=
  if Sparse.active t i then fixed i else raised B (label gs (owner gs i))

theorem enumerate {α : Type} {S : Finset α} {xs : List α} (hn : xs.Nodup)
    (hh : ∀ i, i ∈ xs ↔ i ∈ S) :
    ∃ ys : List (↥S), Complete ys ∧ ys.map Subtype.val = xs := by
  let f (i : {i // i ∈ xs}) : ↥S := ⟨i.val,(hh _).mp i.property⟩
  have he : (xs.attach.map f).map Subtype.val = xs := by
    rw [List.map_map]; exact List.attach_map_subtype_val _
  refine ⟨_,⟨List.Nodup.of_map Subtype.val (by rw [he]; exact hn),?_⟩,he⟩
  intro i
  exact List.mem_map.mpr ⟨⟨i.val,(hh _).mpr i.property⟩,List.mem_attach _ _,rfl⟩

theorem append_complete {α β : Type} {xs : List α} {ys : List β} (hx : Complete xs)
    (hy : Complete ys) : Complete (xs.map (Sum.inl (β := β)) ++ ys.map Sum.inr) := by
  refine ⟨List.nodup_append.mpr ⟨hx.1.map Sum.inl_injective,
    hy.1.map Sum.inr_injective,?_⟩,?_⟩
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    simp
  · rintro (a|b) <;> simp [hx.2,hy.2]

variable {n : ℕ} (X : Instance (Fin n)) (t : ℚ) (v : Trays (Fin n)) {B : ℚ} (hb : 0 < B)

abbrev Label := ↥(X.live t) ⊕ TraysId v

def names (τ : List (Fin n) ↪ ℕ) : Label X t v ↪ ℕ where
  toFun := Sum.elim (fun i => 2*i.val.val) (fun l => 2*τ l.val + 1)
  inj' := by
    rintro (i|i) (j|j) he <;> simp only [Sum.elim_inl,Sum.elim_inr] at he
    · exact congrArg Sum.inl (Subtype.ext (Fin.ext (by omega)))
    · omega
    · omega
    · exact congrArg Sum.inr (Subtype.ext (τ.injective (by omega)))

variable {X t v} {τ : List (Fin n) ↪ ℕ}

theorem fixed_eq (i : ↥(X.live t)) :
    fixed (item X Fin.valEmbedding i.val) =
      item (joint X t v hb) (names X t v τ) (.inl i) := rfl

theorem raised_eq (ht : ∀ l ∈ v.groups, τ l = v.groups.idxOf l) (l : TraysId v) :
    raised B (label (encode X Fin.valEmbedding v.groups) (l.val.map (item X Fin.valEmbedding))) =
      item (joint X t v hb) (names X t v τ) (.inr l) := by
  rw [Boxing.Layers.label_eq X Fin.valEmbedding ht l.val (List.mem_toFinset.mp l.property)]
  rfl

theorem objects_eq (ht : ∀ l ∈ v.groups, τ l = v.groups.idxOf l)
    (hg : Good X B (rest X t).toList v) :
    ∃ ys : List (Label X t v), Complete ys ∧
      objects B (center t (items X)) (encode X Fin.valEmbedding v.groups) =
        ys.map (item (joint X t v hb) (names X t v τ)) := by
  have hd : (direct X t).Nodup := (List.nodup_finRange n).filter _
  have hn := Fine.groups_nodup (hg.perm.nodup_iff.mpr (nodup_toList _)) hg.nonempty
  obtain ⟨ds,hds,he⟩ := enumerate hd (mem_direct (X := X) (t := t))
  obtain ⟨gs,hgs,hg'⟩ := enumerate hn (S := v.groups.toFinset) (fun _ => List.mem_toFinset.symm)
  refine ⟨_,append_complete hds hgs,?_⟩
  rw [objects,center_eq,List.map_append,← he,labels]
  congr 1
  · rw [List.map_map,List.map_map,List.map_map]
    rfl
  · have hh : encode X Fin.valEmbedding v.groups =
        gs.map (fun l => l.val.map (item X Fin.valEmbedding)) := by
      conv_lhs => rw [encode,← hg',List.map_map]
      rfl
    conv_lhs =>
      arg 2
      arg 2
      rw [hh]
    rw [List.map_map,List.map_map,List.map_map]
    apply List.map_congr_left
    intro l _
    exact raised_eq hb ht l

theorem parent_fixed {i : Fin n} (hi : i ∈ X.live t) :
    parent t B (encode X Fin.valEmbedding v.groups) (item X Fin.valEmbedding i) =
      item (joint X t v hb) (names X t v τ) (.inl ⟨i,hi⟩) := by
  rw [parent,ite_eq_left ((active_iff i).mpr (X.mem_live.mp hi))]
  rfl

theorem parent_box (ht : ∀ l ∈ v.groups, τ l = v.groups.idxOf l)
    {i : Fin n} (hi : i ∉ X.live t) (h : container v.groups i ∈ v.groups) :
    parent t B (encode X Fin.valEmbedding v.groups) (item X Fin.valEmbedding i) =
      item (joint X t v hb) (names X t v τ)
        (.inr ⟨container v.groups i,List.mem_toFinset.mpr h⟩) := by
  rw [parent,ite_eq_right (fun ha => hi (X.mem_live.mpr ((active_iff i).mp ha))),
    Boxing.Layers.owner_eq]
  exact raised_eq (X := X) (t := t) hb ht ⟨container v.groups i,List.mem_toFinset.mpr h⟩

end DSA.Join.Pivot.Outside
