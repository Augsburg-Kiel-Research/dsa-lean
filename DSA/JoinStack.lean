/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPivotRows
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-!
# Stacking in key order

A contiguous set in the induced linear order occupies an interval
whose length equals its mass. It can therefore forbid at most two
extra row widths over that mass.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

variable {ι γ : Type} [LinearOrder γ] {X : Instance ι} {C S : Finset ι}
variable {t H B : ℚ} {key : ι → γ}

theorem mass_mono (X : Instance ι) (h : S ⊆ C) : mass X S ≤ mass X C :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (X.pos i).le)

theorem mass_nonneg (X : Instance ι) (C : Finset ι) : 0 ≤ mass X C :=
  sum_nonneg (fun i _ => (X.pos i).le)

def lower (C : Finset ι) (key : ι → γ) (i : ι) := C.filter fun j => key j < key i

def addr (X : Instance ι) (C : Finset ι) (key : ι → γ) (i : ι) := mass X (lower C key i)

def through (C : Finset ι) (key : ι → γ) (i : ι) := C.filter fun j => key j ≤ key i

theorem top_eq (hk : Function.Injective key) {i : ι} (hi : i ∈ C) :
    addr X C key i + X.height i = mass X (through C key i) := by
  have he : through C key i = insert i (lower C key i) := by
    ext j
    simp only [through,lower,mem_filter,mem_insert]
    by_cases h : j = i
    · simp [h,hi]
    · simp [h,le_iff_lt_or_eq,hk.eq_iff]
  rw [he,mass,sum_insert (by simp [lower]),add_comm]
  rfl

theorem address_lt (hk : Function.Injective key) {i j : ι} (hi : i ∈ C)
    (he : key i < key j) : addr X C key i + X.height i ≤ addr X C key j := by
  rw [top_eq hk hi]
  apply mass_mono
  intro u hu
  obtain ⟨hl,hh⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hl,hh.trans_lt he⟩

theorem address_le (X : Instance ι) (C : Finset ι) {i j : ι} (he : key i ≤ key j) :
    addr X C key i ≤ addr X C key j := by
  apply mass_mono
  intro u hu
  obtain ⟨hl,hh⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hl,hh.trans_le he⟩

theorem stack [Fintype ι] (hk : Function.Injective key) (hh : X.peak ≤ H) (t : ℚ) :
    Stack X t H (addr X (X.live t) key) := by
  refine ⟨X.peak_nonneg.trans hh,fun _ _ => mass_nonneg _ _,fun i hi => ?_,
    fun i hi j hj hn => ?_⟩
  · rw [top_eq hk hi]
    exact (mass_mono _ (filter_subset _ _)).trans ((X.load_le_peak t).trans hh)
  · exact (lt_or_gt_of_ne (hk.ne hn)).imp (address_lt hk hi) (address_lt hk hj)

def Consecutive (C S : Finset ι) (key : ι → γ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ u ∈ C, key i ≤ key u → key u ≤ key j → u ∈ S

theorem interval_mass (hk : Function.Injective key) (hs : S ⊆ C)
    (hc : Consecutive C S key) {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hl : ∀ u ∈ S, key i ≤ key u) (hu : ∀ u ∈ S, key u ≤ key j) :
    addr X C key j + X.height j - addr X C key i = mass X S := by
  have he : through C key j = lower C key i ∪ S := by
    ext u
    simp only [through,lower,mem_filter,mem_union]
    constructor
    · rintro ⟨hm,hk⟩
      rcases lt_or_ge (key u) (key i) with h|h
      · exact Or.inl ⟨hm,h⟩
      · exact Or.inr (hc _ hi _ hj _ hm h hk)
    · rintro (⟨hm,h⟩|hm)
      · exact ⟨hm,h.le.trans (hl _ hj)⟩
      · exact ⟨hs hm,hu _ hm⟩
  have hd : Disjoint (lower C key i) S :=
    disjoint_left.mpr (fun _ hm hv => (hl _ hv).not_gt (mem_filter.mp hm).2)
  rw [top_eq hk (hs hj),he,addr,mass,mass,sum_union hd,add_sub_cancel_left]
  rfl

theorem consecutive_cover (hk : Function.Injective key) (hs : S ⊆ C)
    (hc : Consecutive C S key) (hb : 0 < B) (X : Instance ι) :
    Cover X (addr X C key) S B (2*B) := by
  by_cases hn : S.Nonempty
  · obtain ⟨i,hi,hl⟩ := exists_min_image S key hn
    obtain ⟨j,hj,hu⟩ := exists_max_image S key hn
    have hh := interval_mass (X := X) hk hs hc hi hj hl hu
    have he : addr X C key i ≤ addr X C key j + X.height j :=
      (address_le X C (hl j hj)).trans (le_add_of_nonneg_right (X.pos j).le)
    rw [← zero_add (2*B)]
    apply cover_band (l := addr X C key i) hb (mass_nonneg _ _) he _ (by rw [hh,add_zero])
    intro u hv
    refine ⟨address_le X C (hl u hv),?_⟩
    rw [top_eq hk (hs hv),top_eq hk (hs hj)]
    apply mass_mono
    intro w hw
    obtain ⟨hw,hh⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hw,hh.trans (hu u hv)⟩
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨∅,by simp [mass,hb.le],by simp⟩

end DSA.Join.Pivot
