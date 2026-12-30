/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TwoQueuePrefix
public import DSA.Hardness.TwoQueueRole

@[expose] public section

/-!
## Queue partitions through the joining sequence

Ordering each label by arrival and then departure converts a compatible
labeling into a partition. Repeated jobs may retain their original
labels whenever the new height is constant within each class.
-/

namespace DSA

namespace Queue.Compatible
open Finset
variable {J I A : Type} {X : Instance J} {tag : J → A}

/-- Turn a finite labeling into actual ordered lists, allowing empty
lists for unused labels. -/
theorem partition [Fintype J] [Fintype A] (hc : Compatible X tag) :
    ∃ qs, Partition X qs ∧ qs.length = Fintype.card A := by
  classical
  let group (a : A) := (univ.filter (fun i => tag i = a)).toList
  let line (a : A) := order X (group a)
  have mem (i : J) (a : A) : i ∈ group a ↔ tag i = a := by simp [group]
  have present (i : J) (a : A) : i ∈ line a ↔ tag i = a :=
    (order_perm X (group a)).mem_iff.trans (mem i a)
  refine ⟨univ.toList.map line, ⟨List.nodup_flatten.mpr ⟨?_,?_⟩, ?_, ?_⟩, by simp⟩
  · intro l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact (order_perm X (group a)).nodup_iff.mpr (nodup_toList _)
  · apply List.pairwise_map.mpr
    apply (nodup_toList univ).pairwise_of_forall_ne
    intro a _ b _ ne
    apply List.disjoint_left.mpr
    intro i hi hj
    exact ne (((present i a).mp hi).symm.trans ((present i b).mp hj))
  · intro i
    exact List.mem_flatten.mpr ⟨line (tag i), List.mem_map.mpr ⟨tag i,by simp,rfl⟩,
      (present _ _).mpr rfl⟩
  · intro l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    exact hc.ordered (group a) (fun i hi j hj => ((mem i a).mp hi).trans ((mem j a).mp hj).symm)

/-- In particular, splitting and rejoining a whole class preserves the
queue property. The class may have any number of copies per request. -/
theorem byCopies (hc : Compatible X tag) (Y : Instance I) (owner : I → J)
    (start : ∀ i, Y.start i = X.start (owner i))
    (stop : ∀ i, Y.stop i = X.stop (owner i))
    (height : ∀ i j, tag (owner i) = tag (owner j) → Y.height i = Y.height j) :
    Compatible Y (tag ∘ owner) := by
  intro i j e
  refine ⟨height i j e, ?_⟩
  rw [start, start, stop, stop]
  exact (hc _ _ e).2

end Queue.Compatible

namespace Hardness.Two
variable {m q ℓ z L K : ℕ} {J : Type} [Fintype J] (P : Prefix J)

/-- The eight suffix queues are independent of the prefix queues. -/
theorem combined_queues (G : List (Gate m)) (q h : ℕ) (hm : 0 < m) (hh : 3 ≤ h) :
    let C := compile (steps G) q h hm hh
    Queue.Compatible (P.splice C.tape).input (P.spliceTag (C.queueTag h)) :=
  P.splice_queues _ (queues G q h hm hh)

/-- The explicit family has at most 26 times the bit length many queues.
The same numerical bound applies to each intermediate instance by the
copy lemma, provided all members of a label change height together. -/
theorem join_partition (v W : Fin 3 → Fin m → Fin q)
    (hm : 2 ≤ m) (ht : 2*m-1 = 3^ℓ) (hL : L = Nat.clog 2 m)
    (hz : z = max 1 (Nat.clog 3 L)) (hK : K = 14*(2*m-1)) :
    let B := Prefix.build ((3^z-1)/2) (ℓ-z) 2 (by decide)
    let C := compile (steps (program v W L)) q 3 (by omega) (by decide)
    ∃ qs, Queue.Partition (B.P.splice C.tape).input qs ∧
      qs.length ≤ 26*L ∧ qs.length ≤ 26*Nat.clog 2 K := by
  intro B C
  have hc : Queue.Compatible (B.P.splice C.tape).input (B.P.spliceTag (C.queueTag 3)) :=
    combined_queues _ _ _ _ _ _
  obtain ⟨qs,part,size⟩ := hc.partition
  have bound := size.le.trans (Prefix.queue_count hm ht hL hz (by decide : 0 < 2))
  have small := Nat.clog_mono_right 2 (show m ≤ K by omega)
  exact ⟨qs,part,bound,by omega⟩

end Hardness.Two
end DSA
