/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxAuxiliary

@[expose] public section

/-!
# Weighted changes at old endpoints

For each positive integer part reached by the scaled prefix sum of the
endpoint changes, select its first occurrence. Simultaneous endpoints cost
only one mark, even when their combined height crosses several thresholds.
-/

namespace DSA.Box.Auxiliary

open Finset

variable {ι : Type} (X : Instance ι) (A : Finset ι) (event : ι → ℚ) (τ : ℚ)

def through (t : ℚ) := A.filter fun i => event i ≤ t

def massAt (t : ℚ) := ∑ i ∈ through A event t, X.height i

def level (t : ℚ) := ⌊massAt X A event t / τ⌋₊

theorem massAt_nonneg (t : ℚ) : 0 ≤ massAt X A event t :=
  sum_nonneg fun i _ => (X.pos i).le

theorem through_mono {s t : ℚ} (hst : s ≤ t) : through A event s ⊆ through A event t :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hst⟩

theorem massAt_mono {s t : ℚ} (hst : s ≤ t) :
    massAt X A event s ≤ massAt X A event t :=
  sum_le_sum_of_subset_of_nonneg (through_mono _ _ hst) (fun i _ _ => (X.pos i).le)

variable {X A event τ}

theorem level_mono (ht : 0 < τ) {s t : ℚ} (hst : s ≤ t) :
    level X A event τ s ≤ level X A event τ t :=
  Nat.floor_mono (div_le_div_of_nonneg_right (massAt_mono _ _ _ hst) ht.le)

theorem level_reached {t : ℚ} (hh : 0 < level X A event τ t) :
    ∃ i ∈ A, event i ≤ t ∧ level X A event τ (event i) = level X A event τ t := by
  by_cases hn : (through A event t).Nonempty
  · obtain ⟨i,hi,hmax⟩ := exists_max_image _ event hn
    obtain ⟨hia,hit⟩ := mem_filter.mp hi
    have he : through A event (event i) = through A event t :=
      Subset.antisymm (through_mono _ _ hit)
        (fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,hmax j hj⟩)
    exact ⟨i,hia,hit,by rw [level,level,massAt,massAt,he]⟩
  · simp [level,massAt,not_nonempty_iff_eq_empty.mp hn] at hh

def firstAt (X : Instance ι) (A : Finset ι) (event : ι → ℚ) (τ : ℚ) : Finset ℚ :=
  (A.image event).filter fun t =>
    0 < level X A event τ t ∧
      ∀ i ∈ A, level X A event τ (event i) = level X A event τ t → t ≤ event i

theorem mark_count (event : ι → ℚ) (ht : 0 < τ) (hw : ∑ i ∈ A, X.height i ≤ 2) :
    (firstAt X A event τ).card ≤ ⌊2/τ⌋₊ := by
  let f := level X A event τ
  have hf (t : ℚ) : f t ≤ ⌊2/τ⌋₊ := by
    have h : massAt X A event t ≤ 2 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => (X.pos i).le)).trans hw
    exact Nat.floor_mono (div_le_div_of_nonneg_right h ht.le)
  have he (s t : ℚ) (hs : s ∈ firstAt X A event τ) (ht' : t ∈ firstAt X A event τ)
      (h : f s = f t) : s ≤ t := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp ht').1
    exact (mem_filter.mp hs).2.2 i hi h.symm
  rw [← card_range ⌊2/τ⌋₊]
  apply card_le_card_of_injOn (fun t => f t - 1)
  · intro t h
    have hp : 0 < f t := (mem_filter.mp h).2.1
    have hu := hf t
    apply mem_range.mpr
    change f t - 1 < _
    omega
  · intro s hs t ht' h
    have hs0 : 0 < f s := (mem_filter.mp hs).2.1
    have ht0 : 0 < f t := (mem_filter.mp ht').2.1
    change f s - 1 = f t - 1 at h
    have hh : f s = f t := by omega
    exact le_antisymm (he s t hs ht' hh) (he t s ht' hs hh.symm)

theorem first_at_level {t : ℚ} (hp : 0 < level X A event τ t) :
    ∃ m ∈ firstAt X A event τ, m ≤ t ∧ level X A event τ m = level X A event τ t := by
  let S := A.filter (fun i => level X A event τ (event i) = level X A event τ t)
  obtain ⟨i,hi,hit,hf⟩ := level_reached hp
  have hi' : i ∈ S := mem_filter.mpr ⟨hi,hf⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image S event ⟨i,hi'⟩
  obtain ⟨hja,hjt⟩ := mem_filter.mp hj
  refine ⟨event j,mem_filter.mpr ⟨mem_image_of_mem _ hja,hjt.symm ▸ hp,?_⟩,
    (hmin i hi').trans hit,hjt⟩
  exact fun l hl h => hmin l (mem_filter.mpr ⟨hl,h.trans hjt⟩)

/-- The total weight of changes strictly after s through t is below the
marking threshold whenever s and t are in the same gap. -/
theorem inside_gap (ht : 0 < τ) {s t : ℚ} (hst : s ≤ t)
    (hg : ∀ m ∈ firstAt X A event τ, m ≤ t → m ≤ s) :
    ∑ i ∈ A with s < event i ∧ event i ≤ t, X.height i < τ := by
  classical
  have hl : level X A event τ t ≤ level X A event τ s := by
    by_cases h : 0 < level X A event τ t
    · obtain ⟨m,hm,hmt,he⟩ := first_at_level h
      rw [← he]
      exact level_mono ht (hg m hm hmt)
    · omega
  have h₁ := Nat.lt_floor_add_one (massAt X A event t / τ)
  have h₂ := Nat.floor_le (div_nonneg (massAt_nonneg X A event s) ht.le)
  have h₃ : massAt X A event t / τ < massAt X A event s / τ + 1 :=
    h₁.trans_le (add_le_add_left ((Nat.cast_le.mpr hl).trans h₂) _)
  have h₄ : (massAt X A event t - massAt X A event s) / τ < 1 := by
    rw [sub_div]; linarith
  have he : (A.filter fun i => s < event i ∧ event i ≤ t) =
      through A event t \ through A event s := by
    ext i
    simp [through]
    tauto
  rw [he,sum_sdiff_eq_sub (through_mono A event hst)]
  exact (div_lt_one ht).mp h₄

/-- Every inherited label active in D also meets an earlier marked point
on one side of D. -/
def External (X : Instance ι) (A : Finset ι) (D : ℚ → Prop) : Prop :=
  ∀ i ∈ A, (∀ t, D t → X.start i ≤ t) ∨ (∀ t, D t → t < X.stop i)

/-- The only possible change of an inherited request on D. -/
noncomputable def boundary (X : Instance ι) (D : ℚ → Prop) (i : ι) : ℚ := by
  classical
  exact if ∀ t, D t → X.start i ≤ t then X.stop i else X.start i

variable {D E : ℚ → Prop}

theorem External.straddles (ha : External X A D) (hs : ∀ t, E t → D t)
    {i : ι} (hi : i ∈ changing X A E) :
    (∃ t, E t ∧ t < boundary X D i) ∧ (∃ t, E t ∧ boundary X D i ≤ t) := by
  classical
  obtain ⟨hit,hn⟩ := mem_changing.mp hi
  obtain ⟨hi',u,hu,hu'⟩ := mem_touching.mp hit
  obtain ⟨v,hv⟩ := not_forall.mp hn
  obtain ⟨hv,hv'⟩ := not_imp.mp hv
  unfold boundary
  split
  · rename_i h
    exact ⟨⟨u,hu,hu'.2⟩,⟨v,hv,le_of_not_gt (fun h' => hv' ⟨h v (hs v hv),h'⟩)⟩⟩
  · rename_i h
    have hh := (ha i hi').resolve_left h
    exact ⟨⟨v,hv,lt_of_not_ge (fun h' => hv' ⟨h',hh v (hs v hv)⟩)⟩,⟨u,hu,hu'.1⟩⟩

theorem changing_mono (X : Instance ι) (A : Finset ι) (hs : ∀ t, E t → D t) :
    changing X A E ⊆ changing X A D := by
  intro i hi
  obtain ⟨hit,hn⟩ := mem_changing.mp hi
  obtain ⟨hi',u,hu,hu'⟩ := mem_touching.mp hit
  exact mem_changing.mpr ⟨mem_touching.mpr ⟨hi',u,hs u hu,hu'⟩,
    fun h => hn (fun t ht => h t (hs t ht))⟩

noncomputable def changeMarks (X : Instance ι) (A : Finset ι) (D : ℚ → Prop) (τ : ℚ) :=
  firstAt X (changing X A D) (boundary X D) τ

theorem External.variation (ha : External X A D) (hs : ∀ t, E t → D t)
    (ht : 0 < τ) (hg : ∀ s t, E s → E t → ∀ m ∈ changeMarks X A D τ, m ≤ t → m ≤ s) :
    ∑ i ∈ changing X A E, X.height i < τ := by
  let S := changing X A E
  let f := boundary X D
  by_cases hn : S.Nonempty
  · obtain ⟨l,hl,hmin⟩ := exists_min_image S f hn
    obtain ⟨r,hr,hmax⟩ := exists_max_image S f hn
    obtain ⟨s,hse,hsl⟩ := (ha.straddles hs hl).1
    obtain ⟨t,hte,hrt⟩ := (ha.straddles hs hr).2
    have hst : s ≤ t := (hsl.le.trans (hmin r hr)).trans hrt
    apply lt_of_le_of_lt _ (inside_gap (A := changing X A D) (event := f) ht hst
      (hg s t hse hte))
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (X.pos i).le)
    intro i hi
    exact mem_filter.mpr ⟨changing_mono X A hs hi,hsl.trans_le (hmin i hi),
      (hmax i hi).trans hrt⟩
  · change (∑ i ∈ S, X.height i) < _
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact ht

theorem changeMarks_card (ht : 0 < τ) (h1 : τ ≤ 1) (u : ℚ)
    (hw : ∑ i ∈ changing X A D, X.height i ≤ 2) :
    ((insert u (changeMarks X A D τ)).card : ℚ) ≤ 3/τ := by
  have hn := (card_insert_le u (changeMarks X A D τ)).trans
    (Nat.add_le_add_right (mark_count _ ht hw) 1)
  have hc : ((insert u (changeMarks X A D τ)).card : ℚ) ≤
      (⌊2/τ⌋₊ : ℚ) + 1 := by exact_mod_cast hn
  apply hc.trans
  apply le_trans (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2/τ)) 1)
  field_simp
  linarith

end DSA.Box.Auxiliary
