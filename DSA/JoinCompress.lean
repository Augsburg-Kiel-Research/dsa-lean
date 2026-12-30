/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGroups
public import DSA.ReductionOptimum

@[expose] public section

/-!
# Compress after joining

Compress the new tiny requests. We show that these same boxes satisfy
the compression specification for the old tiny requests. Add fractional
allocations within each fiber, and insert the individual members into
the internal layout of the new box. All the old trials then apply.
-/

namespace DSA.Join.Formed
open Finset Box Box.Availability Parameters Reduction
open scoped Classical

variable {ι κ γ δ : Type} [Fintype ι] [Fintype κ]
    {X : Instance ι} {Y : Instance κ} {f : ι → κ} {D : ℕ}
    (h : Formed X Y f) (hs : Limited X Y f (tiny D))

include h hs

theorem member (i : ι) : f i ∈ small Y D ↔ i ∈ small X D := by
  rw [mem_small,mem_small]
  exact ⟨fun hi => (h.height_le i).trans hi,fun hi => (hs i).elim (fun he => he ▸ hi) id⟩

theorem aggregate (w : ι → ℚ) (t : ℚ) :
    (∑ j ∈ here Y (small Y D) t, ∑ i ∈ fiber f j, w i) =
    ∑ i ∈ here X (small X D) t, w i := by
  have hm (i : ι) : f i ∈ here Y (small Y D) t ↔ i ∈ here X (small X D) t := by
    simp only [here,mem_filter,h.member hs,h.active]
  rw [← sum_fiberwise_of_maps_to (g := f) (t := here Y (small Y D) t)
    (fun i hi => (hm i).mpr hi)]
  apply sum_congr rfl
  intro j hj
  congr 1
  ext i
  simp only [mem_fiber,mem_filter]
  exact ⟨fun hi => ⟨(hm i).mp (by rwa [hi]),hi⟩,And.right⟩

omit [Fintype κ] hs in
theorem aggregate_allocation [Fintype δ] {L : δ → ℚ → Prop} {a : ι → δ → ℚ}
    (ha : Allocation X L a) :
    Allocation Y L (fun j d => ∑ i ∈ fiber f j, a i d) := by
  refine ⟨fun _ _ => sum_nonneg (fun _ _ => ha.pos _ _),?_,?_⟩
  · intro j
    rw [sum_comm,h.mass]
    exact sum_congr rfl fun _ _ => ha.total _
  · intro j d hn t ht
    by_contra hl
    apply hn
    apply sum_eq_zero
    intro i hi
    have hh := mem_fiber.mp hi
    exact by_contra fun ha' => hl (ha.allowed i d ha' t ((h.active i t).mp (by rwa [hh])))

theorem internal {τ : ℚ} {Z : Instance γ} (l : Layout Y τ (small Y D) Z) :
    Nonempty (Layout X τ (small X D) Z) := by
  obtain ⟨v,hv⟩ := h.offsets
  let e := fun i : ↥(small X D) => (⟨f i,(h.member hs i).mpr i.property⟩ : ↥(small Y D))
  have ineq (i : ↥(small X D)) : v i + X.height i ≤ Y.height (e i) :=
    (hv.range i).2.trans_eq (one_mul _)
  have ord (i j : ↥(small X D)) (ho : l.offset (e i) + Y.height (e i) ≤ l.offset (e j)) :
      l.offset (e i) + v i + X.height i ≤ l.offset (e j) + v j := by
    rw [add_assoc]
    exact (add_le_add_right (ineq i) _).trans (ho.trans (le_add_of_nonneg_right (hv.range j).1))
  refine ⟨⟨fun i => l.host (e i),fun i => l.offset (e i)+v i,
    fun i t ht => l.lifetime _ t (hv.contain _ t ht),?_,?_⟩⟩
  · intro i
    rw [add_assoc]
    exact ⟨add_nonneg (l.within _).1 (hv.range i).1,
      (add_le_add_right (ineq i) _).trans (l.within _).2⟩
  · intro i j hn hm he
    by_cases hij : e i = e j
    · have hp := hv.sep i j (fun he => hn (Subtype.ext he)) hm (congrArg Subtype.val hij)
      rw [hij,add_assoc,add_assoc]
      exact hp.imp (add_le_add_right · _) (add_le_add_right · _)
    · obtain ⟨t,hi,hj⟩ := X.meet_iff.mp hm
      exact (l.sep _ _ hij (Y.meet_of_active (hv.contain _ t hi) (hv.contain _ t hj)) he).imp
        (ord i j) (ord j i)

noncomputable def pick (h : Formed X Y f) (j : κ) := (h.onto j).choose

omit [Fintype κ] hs in
theorem pick_eq (j : κ) : f (h.pick j) = j := (h.onto j).choose_spec

omit [Fintype κ] hs in
theorem pick_injective : Function.Injective h.pick :=
  Function.LeftInverse.injective (show Function.LeftInverse f h.pick from h.pick_eq)

theorem compress_after [Fintype γ] {τ : ℚ} {Z : Instance γ}
    (c : Compressed Y τ (small Y D) Z) : Compressed X τ (small X D) Z := by
  have hm (i : κ) : h.pick i ∈ small X D ↔ i ∈ small Y D := by
    rw [← h.member hs,h.pick_eq]
  have ha (i : κ) (t : ℚ) : X.Active (h.pick i) t ↔ Y.Active i t := by
    rw [← h.active,h.pick_eq]
  refine ⟨c.count.trans (card_le_card_of_injOn h.pick (fun i hi => (hm i).mpr hi)
    h.pick_injective.injOn),c.height,h.internal hs c.layout.some,?_,?_,?_⟩
  · intro b
    obtain ⟨u,hu,hu'⟩ := c.spans b
    refine ⟨u.image h.pick,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact (hm j).mpr (hu hj)
    · intro t
      rw [hu']
      simp only [exists_mem_image,ha]
  · intro t
    rw [← h.aggregate hs]
    simpa only [← h.mass] using c.total t
  · intro δ _ _ L a o h₁ h₂
    obtain ⟨b,hb,hb'⟩ := c.transfer (h.aggregate_allocation h₁) h₂
    refine ⟨b,hb,fun d t => ?_⟩
    rw [← h.aggregate hs]
    exact hb' d t

end DSA.Join.Formed
