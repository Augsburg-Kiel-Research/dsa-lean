/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveFamilies

/-!
# Sampling all demands in one child

A child lies in a single period in every stopping row. To use the same
finite slot type for all children, outside the child repeat its first
slot. The peaks computed in a child therefore only see its own slots.
-/

@[expose] public section

namespace DSA.Reserve

structure FrameData (S : Type) (cov : S → ℚ → Prop) where
  depth : ℕ
  stops : S
  times : Finset ℚ
  nonempty : times.Nonempty
  covers : ∀ t ∈ times, cov stops t

abbrev Frame (D : ℕ) := FrameData (Stops D) Stops.covers

namespace Frame

variable {D : ℕ} (f : Frame D)

def view {S : Finset ℚ} (t : Option ↥S) : ℚ := match t with
  | none => f.times.min' f.nonempty
  | some x => if x.val ∈ f.times then x.val else f.times.min' f.nonempty

theorem view_mem {S : Finset ℚ} (t : Option ↥S) : f.view t ∈ f.times := by
  cases t with
  | none => exact Finset.min'_mem _ _
  | some x =>
    rw [view]
    split <;> first | assumption | exact Finset.min'_mem _ _

theorem view_same {S : Finset ℚ} (x : ↥S) (h : x.val ∈ f.times) :
    f.view (some x) = x.val := by simp [view,h]

theorem live {S : Finset ℚ} (t : Option ↥S) : f.stops.covers (f.view t) :=
  f.covers _ (f.view_mem t)

end Frame
end DSA.Reserve

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (f : Frame D) (a : T.State y)

abbrev Slot := Option ↥T.root.times

/-- Only atoms already above the candidate can cause a discrepancy
between a charged gap and its useful portion. -/
noncomputable def excluded : Finset (T.Atom y) := by
  classical
  exact univ.filter fun x => ∃ u i g, T.used y f.depth f.stops a u i g ∧
    x ∈ g ∧ i.val < (a.value x).threshold

def SmallExclusion : Prop :=
  Demand.width (T.mesh y).mass (T.excluded y f a) ≤ Scales.error (base D)

theorem initial_exclusion (first : Fin D) (hf : first.val = 0)
    (z : RowId D → Fin (Draw.samples D)) :
    T.SmallExclusion y f ((T.mesh y).initial first z) := by
  classical
  have he : T.excluded y f ((T.mesh y).initial first z) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_,u,i,g,_,_,ht⟩ := mem_filter.mp hx
    change i.val < first.val at ht
    rw [hf] at ht
    exact Nat.not_lt_zero _ ht
  rw [SmallExclusion,he,Demand.width,sum_empty]
  unfold Scales.error
  positivity

variable {T y}

noncomputable def Witness.measure (hw : T.Witness y) (f : Frame D)
    (a : T.State y) (keep : Ranked ι → Bool) :
    Measurement (T.Atom y) (Address.Cell D) T.Slot D where
  action := T.action y f.depth f.stops
  deposit := T.deposit y f.depth f.stops a
  demand u v t := (hw.family (f.live t) f.depth a keep u v).demand
  omitted u v t := (hw.family (f.live t) f.depth a keep u v).waste
  overhang u v t := (hw.family (f.live t) f.depth a keep u v).overhang

theorem Witness.measure_after (hw : T.Witness y) (keep : Ranked ι → Bool) :
    (hw.measure f a keep).after a.value = (T.advance y f.depth f.stops a).value :=
  funext fun x => (T.advance_value y _ _ a x).symm

variable {f a}

theorem Witness.width_omitted (hw : T.Witness y) (keep : Ranked ι → Bool)
    (u : Fin D) (v : Option (Fin D)) (t : T.Slot) (h : T.SmallExclusion y f a) :
    (hw.family (f.live t) f.depth a keep u v).waste ≤ Scales.error (base D) := by
  classical
  let F := hw.family (f.live t) f.depth a keep u v
  have hd : Set.PairwiseDisjoint (↑F.gaps) (fun b : T.Hole y => F.gap b \ F.useful b) :=
    fun _ hi _ hj hne => Disjoint.mono sdiff_subset sdiff_subset (F.disjoint hi hj hne)
  change F.waste ≤ _
  rw [Demand.Family.waste]
  simp only [Demand.width,← sum_biUnion hd]
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => ((T.mesh y).mass_pos x).le)
  intro x hx
  obtain ⟨b,hb,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hg,hu⟩ := mem_sdiff.mp hx
  apply mem_filter.mpr
  exact ⟨mem_univ _,u,b.1,b.2,(mem_usedSet.mp hb).2,hg,
    lt_of_not_ge (fun he => hu (mem_filter.mpr ⟨hg,he⟩))⟩

theorem Witness.physical (hw : T.Witness y) (keep : Ranked ι → Bool)
    (h : T.SmallExclusion y f a) (u : Fin D) (v : Option (Fin D)) (t : T.Slot) :
    (hw.measure f a keep).Physical a.value (hw.family (f.live t) f.depth a keep u v)
      (base D) u v t where
  demand := rfl
  omitted := rfl
  overhang := rfl
  residual := hw.width_omitted keep u v t h
  nonneg _ _ q _ := (T.rounded.pos q.label).le
  sizes b hb := ⟨b.1,family_sizes (f.live t) hb⟩
  counted b hb x hx := by
    obtain ⟨he,hb⟩ := mem_usedSet.mp hb
    refine ⟨?_,Or.inr ?_⟩
    · rw [← he]
      exact (used_status hb hx).2.2.1
    · change (T.deposit y f.depth f.stops a x).isSome
      rw [useful_deposit hb hx]
      rfl

theorem Witness.geometry (hw : T.Witness y) (keep : Ranked ι → Bool)
    (h : T.SmallExclusion y f a) {home : Finset (Ranked ι)} {t : ℚ} (ht : t ∈ f.times)
    (hh : home ⊆ T.rankedAt T.root t)
    (hn : ∀ q ∈ home, f.depth ≤ q.depth → T.claim y f.depth f.stops a q = none) :
    (hw.measure f a keep).Geometry a.value (T.mesh y).mass (base D)
      (fun c => c.1.val) (T.freeBit y home) := by
  have hs : 8 ≤ base D := by have := base_large T.large; have := T.large; omega
  apply Measurement.geometry_of_physical hs (fun x => ((T.mesh y).mass_pos x).le)
    (T.mesh y).total.le _ _ (fun u v t => hw.family (f.live t) f.depth a keep u v)
    (hw.physical keep h)
  · exact fun _ _ h => deposit_available (f.covers t ht) hh hn h
  · exact fun _ _ h => (deposit_location h).1

end DSA.Parameters.Trial
