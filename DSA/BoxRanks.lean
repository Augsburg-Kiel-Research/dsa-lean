/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxAvailability
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Weighted endpoint ranks for ordinary groups

A label's rank is the sum of the heights of preceding labels in endpoint
order. We cut that order at fixed multiples of a threshold. A request
crossing a multiple is retained in the list containing its bottom rank.
-/

namespace DSA.Box

open Finset

variable {ι : Type} (X : Instance ι)

/-- Ordered disjoint intervals within an interval of exactly the total height. -/
structure Ranked (A : Finset ι) (key r : ι → ℚ) : Prop where
  low : ∀ i ∈ A, 0 ≤ r i
  high : ∀ i ∈ A, r i + X.height i ≤ ∑ j ∈ A, X.height j
  sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i + X.height i ≤ r j ∨ r j + X.height j ≤ r i
  order : ∀ i ∈ A, ∀ j ∈ A, key i < key j → r i + X.height i ≤ r j

theorem ranked (A : Finset ι) (key : ι → ℚ) : ∃ r, Ranked X A key r := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image A key h
      obtain ⟨r,hr⟩ := ih (A.erase i) (erase_ssubset hi)
      let w := ∑ j ∈ A.erase i, X.height j
      let f := fun j => if j = i then w else r j
      have hw : w + X.height i = ∑ j ∈ A, X.height j := sum_erase_add _ _ hi
      have hfi : f i = w := by simp [f]
      have hrest (j : ι) (hj : j ≠ i) : f j = r j := by simp [f,hj]
      have hup (j : ι) (hj : j ∈ A) (hne : j ≠ i) : f j + X.height j ≤ w := by
        rw [hrest j hne]
        exact hr.high _ (mem_erase.mpr ⟨hne,hj⟩)
      refine ⟨f,⟨?_,?_,?_,?_⟩⟩
      · intro j hj
        by_cases h : j = i
        · rw [h,hfi]
          exact sum_nonneg (fun j _ => (X.pos j).le)
        · rw [hrest j h]
          exact hr.low _ (mem_erase.mpr ⟨h,hj⟩)
      · intro j hj
        by_cases h : j = i
        · rw [h,hfi]; exact hw.le
        · rw [← hw]
          exact (hup _ hj h).trans (le_add_of_nonneg_right (X.pos i).le)
      · intro j hj k hk hjk
        by_cases h : j = i
        · subst j
          rw [hfi]
          exact Or.inr (hup k hk hjk.symm)
        by_cases h' : k = i
        · subst k
          rw [hfi]
          exact Or.inl (hup j hj hjk)
        rw [hrest j h,hrest k h']
        exact hr.sep j (mem_erase.mpr ⟨h,hj⟩) k (mem_erase.mpr ⟨h',hk⟩) hjk
      · intro j hj k hk hjk
        have h : j ≠ i := fun e => (hmax k hk).not_gt (e ▸ hjk)
        by_cases h' : k = i
        · rw [h',hfi]
          exact hup j hj h
        rw [hrest j h,hrest k h']
        exact hr.order j (mem_erase.mpr ⟨h,hj⟩) k (mem_erase.mpr ⟨h',hk⟩) hjk
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => 0, by constructor <;> simp⟩

variable {X} {A S : Finset ι} {f r : ι → ℚ} {u v d ε : ℚ}

theorem Ranked.sum_le (hr : Ranked X A f r) (hs : S ⊆ A)
    (huv : u ≤ v) (hl : ∀ i ∈ S, u ≤ r i) (hh : ∀ i ∈ S, r i + X.height i ≤ v) :
    ∑ i ∈ S, X.height i ≤ v - u := by
  classical
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image S r h
      have hp (j : ι) (hj : j ∈ S.erase i) : r j + X.height j ≤ r i := by
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        exact (hr.sep _ (hs hj) _ (hs hi) hne).resolve_right
          ((hmax j hj).trans_lt (lt_add_of_pos_right _ (X.pos i))).not_ge
      have hsum := ih (S.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hs)
        (hl _ hi) (fun j hj => hl j (mem_of_mem_erase hj)) hp
      rw [← sum_erase_add _ _ hi]
      linarith [hh i hi]
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      exact sub_nonneg.mpr huv

theorem Ranked.bucket (hr : Ranked X A f r) (hs : S ⊆ A)
    (hd : 0 < d) (he : 0 ≤ ε) (hh : ∀ i ∈ S, X.height i ≤ ε)
    (k : ℕ) (hk : ∀ i ∈ S, ⌊r i / d⌋₊ = k) :
    ∑ i ∈ S, X.height i ≤ d + ε := by
  have hl (i : ι) (hi : i ∈ S) : (k : ℚ)*d ≤ r i := by
    rw [← hk _ hi]
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (hr.low _ (hs hi)) hd.le))
  have hu (i : ι) (hi : i ∈ S) : r i + X.height i ≤ (k : ℚ)*d + d + ε := by
    have hlt := Nat.lt_floor_add_one (r i / d)
    rw [hk _ hi,div_lt_iff₀ hd,add_mul,one_mul] at hlt
    exact add_le_add hlt.le (hh i hi)
  have := hr.sum_le hs (by linarith) hl hu
  linarith

theorem Ranked.initial (hr : Ranked X A f r) (hs : S ⊆ A)
    (hd : 0 ≤ d) (he : 0 ≤ ε) (hh : ∀ i ∈ S, X.height i ≤ ε) (hl : ∀ i ∈ S, r i < d) :
    ∑ i ∈ S, X.height i ≤ d + ε := by
  have hu (i : ι) (hi : i ∈ S) := add_le_add (hl _ hi).le (hh i hi)
  have := hr.sum_le hs (add_nonneg hd he) (fun i hi => hr.low i (hs hi)) hu
  simpa using this

/-- All labels in the initial segment up through a specified key have total
height at least the rank of the specified label. -/
theorem Ranked.prefix (hr : Ranked X A f r) (hs : S ⊆ A) {i : ι} (hi : i ∈ A)
    (hall : ∀ j ∈ A, f j ≤ f i → j ∈ S) :
    r i ≤ ∑ j ∈ S, X.height j := by
  classical
  have hu (j : ι) (hj : j ∈ A \ S) : r i ≤ r j := by
    obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
    exact (le_add_of_nonneg_right (X.pos i).le).trans (hr.order _ hi j hj
      (lt_of_not_ge (fun h => hn (hall j hj h))))
  have hh := hr.sum_le (sdiff_subset (s := A) (t := S))
    ((le_add_of_nonneg_right (X.pos i).le).trans (hr.high i hi)) hu
    (fun j hj => hr.high j (mem_sdiff.mp hj).1)
  rw [sum_sdiff_eq_sub hs] at hh
  linarith

/-- Every mixed bucket is the same one: an included label preceding an
excluded label forces weakly ordered bucket numbers. -/
theorem Ranked.mixed (hr : Ranked X A f r) (hd : 0 < d) (hi : ∀ i ∈ S, i ∈ A)
    (hm : ∀ i ∈ S, ∃ j ∈ A, ⌊r i / d⌋₊ = ⌊r j / d⌋₊ ∧ ∀ k ∈ S, f j < f k) :
    ∃ k : ℕ, ∀ i ∈ S, ⌊r i / d⌋₊ = k := by
  by_cases hn : S.Nonempty
  · have le (i : ι) (hi' : i ∈ S) (j : ι) (hj : j ∈ S) :
        ⌊r i / d⌋₊ ≤ ⌊r j / d⌋₊ := by
      obtain ⟨l,hl,he,hkey⟩ := hm i hi'
      rw [he]
      exact Nat.floor_mono (div_le_div_of_nonneg_right
        ((le_add_of_nonneg_right (X.pos l).le).trans
          (hr.order _ hl _ (hi _ hj) (hkey j hj))) hd.le)
    obtain ⟨j,hj⟩ := hn
    exact ⟨_,fun i hi' => le_antisymm (le i hi' j hj) (le j hj i hi')⟩
  · exact ⟨0,fun i hi' => False.elim (hn ⟨i,hi'⟩)⟩

end DSA.Box
