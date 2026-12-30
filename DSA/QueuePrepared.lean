/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueClasses

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! The output records and the tickets for all heights together.
The (supplier, start) pair suffices to bound the number of records,
including all virtual copies. -/

structure Ready (q : Task) : Prop where
  good : ∀ a ∈ classes q, Good (plan q a) (slice q a)
  pos : ∀ a ∈ classes q, 0 < a
  peak_nonneg : 0 ≤ Machine.peak q.2
  nonempty : 0 < (classes q).length
  parameter : 0 < q.1

theorem ready {n d : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) (hd : 0 < d) :
    Ready (task X d) :=
  ⟨fun _ ha => good X hd ha,fun _ ha => class_pos X ha,
    (peak_eq X).symm ▸ X.peak_nonneg,classes_pos X _,hd⟩

variable {q : Task} {o v : Out} {a : ℚ} {i j : Item}

theorem Ready.catalog (h : Ready q) (ha : a ∈ classes q) :
    Catalog (plan q a) (slice q a) (steps q) (emit q a) := (h.good a ha).catalog _

theorem Ready.height (h : Ready q) (ha : a ∈ classes q) (ho : o ∈ emit q a) :
    size (job o) = a := by
  have hh := (h.catalog ha).origin o ho
  exact hh.height.trans (mem_slice.mp hh.from_list).2

theorem Ready.origin (h : Ready q) (ho : o ∈ build q) : Origin (data q) o := by
  obtain ⟨a,ha,ho⟩ := mem_build.mp ho
  exact ((h.catalog ha).origin _ ho).sub (slice_sub q a).subset

theorem Ready.at_size (h : Ready q) (ho : o ∈ build q) :
    size (job o) ∈ classes q ∧ o ∈ emit q (size (job o)) := by
  obtain ⟨a,ha,ho⟩ := mem_build.mp ho
  rw [h.height ha ho]
  exact ⟨ha,ho⟩

theorem Ready.unique (h : Ready q) (ho : o ∈ build q) (hv : v ∈ build q) : Separate o v := by
  intro ht he
  have hh := (h.origin ho).height.trans ((congrArg size he).trans (h.origin hv).height.symm)
  obtain ⟨ha,ho'⟩ := h.at_size ho
  have hv' := (h.at_size hv).2
  rw [hh] at ha ho'
  exact (h.catalog ha).unique o ho' v hv' ht he

theorem Ready.output_length (h : Ready q) : (build q).length ≤ (data q).length ^ 2 := by
  let f (o : Out) := (owner o,start (job o))
  let T := (data q).toFinset ×ˢ ((data q).map start).toFinset
  rw [← List.toFinset_card_of_nodup (built_nodup _)]
  apply le_trans (b := T.card)
  · apply card_le_card_of_injOn f
    · intro o ho
      have hh := h.origin (List.mem_toFinset.mp ho)
      exact mem_product.mpr ⟨List.mem_toFinset.mpr hh.from_list,
        List.mem_toFinset.mpr (List.mem_map.mpr hh.clock)⟩
    intro o ho v hv he
    have hu := List.mem_toFinset.mp ho
    have hw := List.mem_toFinset.mp hv
    have hh : start (job o) = start (job v) := congrArg Prod.snd he
    exact h.unique hu hw ⟨hh.trans_lt (h.origin hw).valid,hh.symm.trans_lt (h.origin hu).valid⟩
      (congrArg (Prod.fst : Item × ℚ → Item) he)
  · rw [card_product,pow_two]
    exact Nat.mul_le_mul (List.toFinset_card_le _) ((List.toFinset_card_le _).trans
      (by simp))

theorem Ready.valid (h : Ready q) (hi : i ∈ data q) :
    (∃ o ∈ build q, pick q i = redeem o ∧ Includes (job o) i ∧ size (job o) = size i) ∨
    (∃ k < capacity (plan q (size i)) (steps q), pick q i = seat k) := by
  have ha := class_mem hi
  have hv := (h.good _ ha).allocation.valid i (mem_slice.mpr ⟨hi,rfl⟩)
  rcases hv with ⟨o,ho,he,ht⟩ | ⟨k,hk,he⟩
  · exact Or.inl ⟨o,mem_build.mpr ⟨_,ha,ho⟩,he,ht,h.height ha ho⟩
  exact Or.inr ⟨k,hk,he⟩

theorem Ready.inj (h : Ready q) (hi : i ∈ data q) (hj : j ∈ data q)
    (ht : Touch i j) (hh : size i = size j) (he : pick q i = pick q j) : i = j := by
  rw [pick,pick,← hh] at he
  exact (h.good _ (class_mem hi)).allocation.sep _ (mem_slice.mpr ⟨hi,rfl⟩) _
    (mem_slice.mpr ⟨hj,hh.symm⟩) ht he

end DSA.Queue.Global
