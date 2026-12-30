/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeProjection
public import DSA.ChangePlan

@[expose] public section

/-!
# An interface between two consecutive runs

A surviving interval has a specified slot in its own run and cannot
contain one of a different rank. A meeting across a cut therefore
touches the last and first specified slots around that cut.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}

variable {s : ℕ} {T : Table s} {c : Fin s}

structure Labelled (X : Instance ι) (A : Finset ι) (T : Table s) (c : Fin s)
    (label : ι → ℕ) : Prop where
  witness : ∀ i ∈ A, ∃ t ∈ T.pure c, X.Active i t
  rank : ∀ i ∈ A, ∀ t ∈ T.pure c, X.Active i t → T.rank c t = label i

namespace Labelled
variable {label : ι → ℕ} (h : Labelled X A T c label)
include h

theorem upper (hi : i ∈ A) : label i ≤ T.top c := by
  obtain ⟨t,ht,ha⟩ := h.witness _ hi
  rw [← h.rank _ hi _ ht ha]
  exact (T.runs c).bound _

theorem adjacent (hi : i ∈ A) (hj : j ∈ A) (hm : X.Meet i j) :
    label j ≤ label i + 1 := by
  by_contra! hlt
  obtain ⟨t,ht,ha⟩ := h.witness _ hi
  obtain ⟨u,hu,hb⟩ := h.witness _ hj
  obtain ⟨x,hx,hk⟩ := (T.runs c).hit (label i+1) (by omega) (hlt.le.trans (h.upper hj))
  change T.rank c x = _ at hk
  have ht' : t < x := by
    apply lt_of_not_ge
    intro he
    have := (show T.rank c x ≤ T.rank c t from (T.runs c).mono he)
    rw [h.rank _ hi _ ht ha] at this
    omega
  have hu' : x < u := by
    apply lt_of_not_ge
    intro he
    have := (show T.rank c u ≤ T.rank c x from (T.runs c).mono he)
    rw [h.rank _ hj _ hu hb] at this
    omega
  by_cases he : x < X.stop i
  · have := h.rank i hi x hx ⟨ha.1.trans ht'.le,he⟩
    omega
  have := h.rank j hj x hx ⟨(hm.2.trans_le (le_of_not_gt he)).le,hu'.trans hb.2⟩
  omega

theorem cross {k : ℕ} {x z : ℚ}
    (hx : x ∈ T.pure c) (hl : T.rank c x ≤ k) (hz : z ∈ T.pure c) (hu : k < T.rank c z)
    (hleft : ∀ t ∈ T.pure c, T.rank c t ≤ k → t ≤ x)
    (hright : ∀ t ∈ T.pure c, k < T.rank c t → z ≤ t)
    (hi : i ∈ A) (hj : j ∈ A) (hm : X.Meet i j)
    (h₁ : label i ≤ k) (h₂ : k < label j) : X.Active i x ∧ X.Active j z := by
  obtain ⟨t,ht,ha⟩ := h.witness _ hi
  obtain ⟨u,hu',hb⟩ := h.witness _ hj
  have htx := hleft t ht ((h.rank _ hi _ ht ha).le.trans h₁)
  have hzu := hright u hu' (h₂.trans_le (h.rank _ hj _ hu' hb).ge)
  have hxz : x < z := lt_of_not_ge fun h => (hl.trans_lt hu).not_ge ((T.runs c).mono h)
  have h₃ : x < X.start j := by
    apply lt_of_not_ge
    intro he
    have := h.rank j hj x hx ⟨he,hxz.trans (hzu.trans_lt hb.2)⟩
    omega
  have h₄ : X.stop i ≤ z := by
    apply le_of_not_gt
    intro he
    have := h.rank i hi z hz ⟨ha.1.trans (htx.trans hxz.le),he⟩
    omega
  exact ⟨⟨ha.1.trans htx,h₃.trans hm.2⟩,⟨(hm.2.trans_le h₄).le,hzu.trans_lt hb.2⟩⟩

theorem interface (hb : 0 ≤ B)
    (hw : ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → 0 ≤ w i j)
    (hp : ∀ x z, x ≤ z → Budget X y (view X A x z) w B) (k : ℕ) :
    ∃ score : ι → ℝ, (∀ i ∈ A, 0 ≤ score i ∧ score i ≤ B) ∧
      ∀ i ∈ A, ∀ j ∈ A, Arc X y i j → score i ≤ score j ∧
        ((label i ≤ k ∧ k < label j ∨ label j ≤ k ∧ k < label i) →
          score i + w i j ≤ score j) := by
  let L := (T.pure c).filter fun t => T.rank c t ≤ k
  let R := (T.pure c).filter fun t => k < T.rank c t
  have left (i : ι) (hi : i ∈ A) (h₁ : label i ≤ k) : L.Nonempty := by
    obtain ⟨t,ht,ha⟩ := h.witness _ hi
    exact ⟨t,mem_filter.mpr ⟨ht,(h.rank _ hi _ ht ha).le.trans h₁⟩⟩
  have right (i : ι) (hi : i ∈ A) (h₁ : k < label i) : R.Nonempty := by
    obtain ⟨t,ht,ha⟩ := h.witness _ hi
    exact ⟨t,mem_filter.mpr ⟨ht,h₁.trans_le (h.rank _ hi _ ht ha).ge⟩⟩
  by_cases hn : L.Nonempty ∧ R.Nonempty
  · let x := L.max' hn.1
    let z := R.min' hn.2
    obtain ⟨hx,hl⟩ := mem_filter.mp (show x ∈ L from max'_mem _ _)
    obtain ⟨hz,hu⟩ := mem_filter.mp (show z ∈ R from min'_mem _ _)
    have hleft (t : ℚ) (ht : t ∈ T.pure c) (h : T.rank c t ≤ k) : t ≤ x :=
      le_max' _ _ (mem_filter.mpr ⟨ht,h⟩)
    have hright (t : ℚ) (ht : t ∈ T.pure c) (h : k < T.rank c t) : z ≤ t :=
      min'_le _ _ (mem_filter.mpr ⟨ht,h⟩)
    have hxz : x ≤ z := le_of_not_gt fun h => (hl.trans_lt hu).not_ge ((T.runs c).mono h.le)
    have hr (i : ι) (hi : i ∈ A) : Reaches X x z i := by
      obtain ⟨t,ht,ha⟩ := h.witness _ hi
      exact ⟨t,ha,(le_or_gt (T.rank c t) k).imp (hleft _ ht) (hright _ ht)⟩
    obtain ⟨p⟩ := projection hxz hb hw hr (hp x z hxz)
    refine ⟨p.score,p.bound,fun i hi j hj he => ⟨p.mono i hi j hj he,?_⟩⟩
    rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · obtain ⟨ha,hb⟩ := h.cross hx hl hz hu hleft hright hi hj he.1 h₁ h₂
      exact p.strict _ hi _ hj he (Or.inl ha) (Or.inr hb)
    · obtain ⟨ha,hb⟩ := h.cross hx hl hz hu hleft hright hj hi (X.meet_symm he.1) h₁ h₂
      exact p.strict _ hi _ hj he (Or.inr hb) (Or.inl ha)
  · refine ⟨fun _ => 0,fun _ _ => ⟨le_rfl,hb⟩,fun i hi j hj he => ⟨le_rfl,?_⟩⟩
    rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact (hn ⟨left _ hi h₁,right _ hj h₂⟩).elim
    · exact (hn ⟨left _ hj h₁,right _ hi h₂⟩).elim

end Labelled
end
end DSA.Batch.Change
