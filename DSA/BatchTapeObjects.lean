/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeLine

@[expose] public section

namespace DSA.Batch.Code
open Machine

/-! The encoded occurrence list has duplicates. The object keys
provide an injection from actual batch objects. Deduplication thus
gives exactly the finite instance on which the grid search is run. -/

variable {n : ℕ} {X : Instance (Fin n)} {p : Params} {tag : Fin n → Fin p.Q}
    (ht : Compatible X p tag)

abbrev Group (h : Compatible X p tag) := (queues h).family.Object

def key : Group ht → Key
  | .inl i => (0,i.val.val)
  | .inr ⟨q,j⟩ => (q.val+1,j.val)

def encode (o : Group ht) : Object :=
  let Y := (queues ht).family.objects
  (key ht o,Y.start o,Y.stop o,Y.height o)

theorem key_inj : Function.Injective (key ht) := by
  rintro (i|⟨q,j⟩) (l|⟨r,k⟩) h
  · exact congrArg Sum.inl (Subtype.ext (Fin.ext (congrArg Prod.snd h)))
  · exact (Nat.zero_ne_add_one _ (congrArg Prod.fst h)).elim
  · exact (Nat.zero_ne_add_one _ (congrArg Prod.fst h.symm)).elim
  have he : q = r := Fin.ext (Nat.succ.inj (congrArg Prod.fst h))
  subst r
  have hj : j = k := Fin.ext (congrArg Prod.snd h)
  rw [hj]

theorem encode_inj : Function.Injective (encode ht) :=
  fun _ _ he => key_inj ht (congrArg Prod.fst he)

theorem describe_eq (i : Fin n) : describe (source X p tag) (raw X i) =
    (encode ht ((queues ht).owner i),(queues ht).bottom i) := by
  rw [describe,Queues.owner,Queues.bottom]
  by_cases hi : i ∈ small p X
  · rw [ite_eq_left ((tiny_eq X p tag i).mpr hi),dite_eq_left hi,dite_eq_left hi]
    dsimp only
    rw [rank_eq ht i hi,width_eq ht i hi,label_eq,line_eq ht]
    let L := (queues ht).line (tag i)
    let j := L.owner i ((queues ht).included i hi)
    have hb := block_eq X p L j
    refine Prod.ext (Prod.ext rfl hb) ?_
    change _ * X.height i = (L.level i ((queues ht).included i hi) : ℚ) * L.h
    rw [L.heights i ((queues ht).included i hi)]
    rfl
  · rw [ite_eq_right (mt (tiny_eq X p tag i).mp hi),dite_eq_right hi,dite_eq_right hi]
    rfl

theorem records_eq : records (source X p tag) = (List.finRange n).map
    (fun i => (encode ht ((queues ht).owner i),(queues ht).bottom i)) := by
  rw [records,data_eq,List.map_map]
  exact List.map_congr_left fun i _ => describe_eq ht i

def ids := (queues ht).labels (List.finRange n)
abbrev Index (h : Compatible X p tag) := Fin (ids h).length

theorem ids_nodup : (ids ht).Nodup := List.nodup_dedup _

def perm : Index ht ≃ Group ht where
  toFun := (ids ht).get
  invFun o := ⟨_,List.idxOf_lt_length_iff.mpr ((queues ht).complete (fun _ => List.mem_finRange _) o)⟩
  left_inv i := Fin.ext (List.get_idxOf (ids_nodup ht) i)
  right_inv _ := List.idxOf_get _

theorem objects_eq : objects (source X p tag) = (ids ht).map (encode ht) := by
  rw [objects,records_eq ht,List.map_map,ids,Queues.labels,← List.dedup_map_of_injective
    (encode_inj ht),List.map_map]
  rfl

theorem idx_owner (o : Group ht) :
    (objects (source X p tag)).idxOf (encode ht o) = ((perm ht).symm o).val := by
  rw [objects_eq ht,idx_map (encode_inj ht)]
  rfl

end DSA.Batch.Code
