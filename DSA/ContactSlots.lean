/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactTest

@[expose] public section

/-!
# Only arrival slots are needed

For each slot, move to the latest arrival of any live job. This can
add jobs, so copying the boundary variables from that slot is safe.
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] (p : Params) (X : Instance ι)

structure FiniteTest (x : ι → ℝ) (y : ι → ι → ℝ) (z : ℝ) : Prop where
  pos : 0 ≤ z
  jobs : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  fees : ∀ k j, 0 ≤ y k j ∧ y k j ≤ 1
  contact : ∀ k, ∀ i ∈ active X (small p X) (X.start k), ∀ j ∈ medium p X, X.Meet i j →
    1 ≤ x i + x j + y k j
  slot : ∀ k, price X x (active X (small p X) (X.start k)) +
    price X x (active X (medium p X) (X.start k)) +
    2*(p.W:ℝ)*(∑ j ∈ medium p X, y k j) ≤ z

theorem finite_test (z : ℝ) : z ∈ values p X ↔ ∃ x y, FiniteTest p X x y z := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨x,fun k => y (X.start k),h.pos,h.jobs,fun k => h.fees _,fun k => h.contact _,
      fun k => h.slot _⟩
  rintro ⟨x,y,h⟩
  have hk (t : ℚ) (ht : (X.live t).Nonempty) :
      ∃ k, ∀ s, active X s t ⊆ active X s (X.start k) := by
    obtain ⟨i,hi,hm⟩ := exists_max_image (X.live t) X.start ht
    refine ⟨i,?_⟩
    intro s j hj
    obtain ⟨hj,ha⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,hm j (X.mem_live.mpr ha),(X.mem_live.mp hi).1.trans_lt ha.2⟩
  let f (t : ℚ) := if ht : (X.live t).Nonempty then y (hk t ht).choose else fun _ => 0
  refine ⟨x,f,h.pos,h.jobs,?_,?_,?_⟩
  · intro t j
    unfold f
    split
    · exact h.fees _ _
    · exact ⟨le_rfl,zero_le_one⟩
  · intro t i hi
    have ht := show (X.live t).Nonempty from ⟨i,X.mem_live.mpr (mem_filter.mp hi).2⟩
    simp only [f,dite_eq_left ht]
    exact h.contact _ i ((hk t ht).choose_spec _ hi)
  · intro t
    unfold f
    split
    · rename_i ht
      have hp (s : Finset ι) :
          price X x (active X s t) ≤ price X x (active X s (X.start (hk t ht).choose)) :=
        sum_le_sum_of_subset_of_nonneg ((hk t ht).choose_spec _)
          fun i _ _ => mul_nonneg (X.height_pos i).le (h.jobs i).1
      exact (add_le_add_left (add_le_add (hp _) (hp _)) _).trans (h.slot _)
    · rename_i ht
      have he (s : Finset ι) : active X s t = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        rintro ⟨i,hi⟩
        exact ht ⟨i,X.mem_live.mpr (mem_filter.mp hi).2⟩
      simpa [he,price] using h.pos

end DSA.Batch.Contact
