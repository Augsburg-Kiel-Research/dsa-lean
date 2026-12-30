/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchTapeRows

@[expose] public section

namespace DSA.Batch.Code
open Machine

/-! The dynamic queue filter and stable endpoint sorting reproduce
the sequence of the combinatorial proof, including ties. -/

variable {n : ℕ} {X : Instance (Fin n)} {p : Params} {tag : Fin n → Fin p.Q}
    (ht : Compatible X p tag)

def queues := Queues.make tag ht (by simp) (List.finRange n) (List.nodup_finRange n)
  (fun _ => List.mem_finRange _)

theorem line_eq (q : Fin p.Q) :
    line (source X p tag) q.val = ((queues ht).line q).xs.map (raw X) := by
  let ys := (List.finRange n).filter fun i => decide (i ∈ small p X ∧ tag i = q)
  have he : fiber (source X p tag) q.val = ys.map (raw X) := by
    rw [fiber,data_eq,List.filter_map]
    unfold ys
    congr 1
    apply List.filter_congr
    intro i _
    simp [label_eq,tiny_eq,Function.comp_apply,Fin.val_inj]
  rw [line,he]
  symm
  change (Queue.order X ys).map (raw X) = _
  apply List.map_mergeSort
  intro i _ j _
  rfl

theorem raw_inj (X : Instance (Fin n)) : Function.Injective (raw X) :=
  fun _ _ he => Fin.ext (congrArg Prod.snd he)

theorem idx_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    by_cases h : x = y
    · simp [h]
    simp [beq_eq_false_iff_ne.mpr (Ne.symm h),beq_eq_false_iff_ne.mpr (hf.ne (Ne.symm h))]

theorem rank_eq (i : Fin n) (hi : i ∈ small p X) :
    rank (source X p tag) (raw X i) =
      (((queues ht).line (tag i)).number i ((queues ht).included i hi)).val := by
  rw [rank,label_eq,line_eq ht,idx_map (raw_inj X)]
  rfl

theorem width_eq (i : Fin n) (hi : i ∈ small p X) :
    width (source X p tag) (raw X i) = ((queues ht).line (tag i)).pieces.b := by
  change ⌈p.B / X.height i⌉₊ = _
  rw [((queues ht).line (tag i)).heights i ((queues ht).included i hi)]
  rfl

theorem fetch_raw (X : Instance (Fin n)) (xs : List (Fin n)) (i : Fin xs.length) :
    fetch (xs.map (raw X)) i.val = raw X (xs.get i) := by
  have hh : i.val < (xs.map (raw X)).length := by simp
  rw [fetch_eq _ ⟨i.val,hh⟩]
  simp

theorem block_eq (X : Instance (Fin n)) (p : Params) (L : Sequence X p) (j : L.Index) :
    block (L.xs.map (raw X)) L.pieces.b j.val p.V =
      (L.hull.start j,L.hull.stop j,L.hull.height j) := by
  unfold block
  rw [List.length_map]
  have h₁ := fetch_raw X L.xs (L.pieces.first j)
  have h₂ := fetch_raw X L.xs (L.pieces.last j)
  change fetch _ (j.val*L.pieces.b + 0) = _ at h₁
  rw [add_zero] at h₁
  change fetch _ (j.val*L.pieces.b + (min L.pieces.b (L.xs.length-j.val*L.pieces.b)-1)) = _ at h₂
  dsimp only
  rw [h₁,h₂]
  rfl

end DSA.Batch.Code
