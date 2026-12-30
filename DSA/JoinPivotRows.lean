/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPivotCells

@[expose] public section

/-!
# Width of rows touching a stack

A covered address interval costs its length plus at most two row
widths. Having enough rows after paying for the covered intervals
is sufficient for the greedy pass on either side.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {t H B D : ℚ} {r : Bool} {y : ι → ℚ}

def touched (B l u : ℚ) := Ico ⌊l/B⌋₊ ⌈u/B⌉₊

theorem touched_bound {l u : ℚ} (hb : 0 < B) (hl : 0 ≤ l) (hu : l ≤ u) :
    (touched B l u).card * B ≤ u-l+2*B := by
  have he : ⌊l/B⌋₊ ≤ ⌈u/B⌉₊ :=
    (Nat.floor_mono (div_le_div_of_nonneg_right hu hb.le)).trans (Nat.floor_le_ceil _)
  rw [touched,Nat.card_Ico,Nat.cast_sub he,sub_mul]
  have hx := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (l/B))
  have hy := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (div_nonneg (hl.trans hu) hb.le)) hb
  rw [add_mul,div_mul_cancel₀ _ hb.ne'] at hy
  linarith

theorem outside_touch {l u : ℚ} (hb : 0 < B) (hl : 0 ≤ l) {k : ℕ}
    (hk : k ∉ touched B l u) : k*B+B ≤ l ∨ u ≤ k*B := by
  rw [touched,mem_Ico] at hk
  by_cases hh : ⌊l/B⌋₊ ≤ k
  · have hh' : ⌈u/B⌉₊ ≤ k := le_of_not_gt fun h => hk ⟨hh,h⟩
    exact Or.inr ((div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hh')))
  · have hh' : k+1 ≤ ⌊l/B⌋₊ := lt_of_not_ge hh
    have hu := (le_div_iff₀ hb).mp ((Nat.cast_le.mpr hh').trans
      (Nat.floor_le (div_nonneg hl hb.le)))
    simpa [add_mul] using Or.inl (b := u ≤ k*B) hu

def Cover (X : Instance ι) (y : ι → ℚ) (S : Finset ι) (B D : ℚ) : Prop :=
  ∃ F : Finset ℕ, (F.card : ℚ)*B ≤ mass X S + D ∧
    ∀ k ∉ F, ∀ j ∈ S, k*B+B ≤ y j ∨ y j + X.height j ≤ k*B

omit [Fintype ι] in
theorem cover_band {S : Finset ι} {l u : ℚ} (hb : 0 < B) (hl : 0 ≤ l) (hu : l ≤ u)
    (hs : ∀ i ∈ S, l ≤ y i ∧ y i + X.height i ≤ u)
    (hh : u-l ≤ mass X S + D) : Cover X y S B (D+2*B) := by
  refine ⟨touched B l u,by linarith [touched_bound hb hl hu],?_⟩
  intro k hk j hj
  exact (outside_touch hb hl hk).imp (fun h => h.trans (hs j hj).1)
    (fun h => (hs j hj).2.trans h)

theorem covered_palette (hb : 0 < B) (he : ∀ i ∈ side X t r, X.height i = B)
    (hh : X.peak + D + B ≤ H)
    (hf : ∀ i ∈ side X t r, Cover X y (present X (X.live t) (sample X r i)) B D) :
    ∃ A : Palette X t H y r, ∀ k, A.base k = k*B := by
  have hc : ∀ i, ∃ F : Finset ℕ, i ∈ side X t r →
      (F.card : ℚ)*B ≤ mass X (present X (X.live t) (sample X r i)) + D ∧
      ∀ k ∉ F, ∀ j ∈ X.live t, X.Meet i j → k*B+B ≤ y j ∨ y j+X.height j ≤ k*B := by
    intro i
    by_cases hi : i ∈ side X t r
    · obtain ⟨F,hw,ha⟩ := hf i hi
      exact ⟨F,fun _ => ⟨hw,fun k hk j hj hm =>
        ha k hk j (mem_filter.mpr ⟨hj,central hi hj hm⟩)⟩⟩
    · exact ⟨∅,fun h => False.elim (hi h)⟩
  choose F hw using hc
  refine ⟨⟨fun k => k*B,fun i => range ⌊H/B⌋₊ \ F i,?_,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro i hi
    have hu := (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one (H/B))
    have hg := side_load he (sample X r i)
    have hl := (hw i hi).1
    have ht : (present X (side X t r) (sample X r i)).card + (F i).card ≤ ⌊H/B⌋₊ := by
      apply (Nat.cast_le (α := ℚ)).mp
      rw [Nat.cast_add]
      apply le_of_mul_le_mul_right _ hb
      linarith
    have hv := le_card_sdiff (F i) (range ⌊H/B⌋₊)
    rw [card_range] at hv
    omega
  · exact fun _ _ _ _ => mul_nonneg (Nat.cast_nonneg _) hb.le
  · intro i hi k hk
    have hu : k+1 ≤ ⌊H/B⌋₊ := mem_range.mp (mem_sdiff.mp hk).1
    have hn : 0 ≤ H/B := by
      by_contra! h
      rw [Nat.floor_of_nonpos h.le] at hu
      omega
    have hv := (le_div_iff₀ hb).mp ((Nat.cast_le.mpr hu).trans (Nat.floor_le hn))
    rw [he i hi]
    simpa [add_mul] using hv
  · intro i hi k _ j hj l _ hn
    rw [he i hi,he j hj]
    have step {a c : ℕ} (h : a < c) : a*B+B ≤ c*B := by
      have hh := Nat.cast_le (α := ℚ) |>.mpr (show a+1 ≤ c from h)
      simpa [add_mul] using mul_le_mul_of_nonneg_right hh hb.le
    exact (lt_or_gt_of_ne hn).imp step step
  · intro i hi k hk j hj hm
    rw [he i hi]
    exact (hw i hi).2 k (mem_sdiff.mp hk).2 j hj hm

theorem covered_extension (hb : 0 < B) (he : ∀ i ∈ side X t r, X.height i = B)
    (hh : X.peak + D + B ≤ H)
    (hf : ∀ i ∈ side X t r, Cover X y (present X (X.live t) (sample X r i)) B D) :
    ∃ z, Extension X t H y r z := by
  obtain ⟨A,_⟩ := covered_palette hb he hh hf
  exact A.extend

end DSA.Join.Pivot
