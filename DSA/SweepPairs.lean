/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSigns
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Making each numerator even

Visit unordered pairs of destinations once each. At a visit, sign exactly
the requests whose two current numerators are odd. Adding opposite signs
preserves the row sum. Every even entry stays even and every zero stays
zero. At the end each row has at most one odd entry, hence none if the
row sum is even. Each pair changes each affected active count by at most
one, simultaneously for every time.
-/

namespace DSA.Sweep.Pairs

open Finset

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq ι] [DecidableEq δ]
  (X : Instance ι)

/-- Amount at a particular destination, in units of the numerator. -/
def amount (v : ι → δ → ℤ) (j : δ) (t : ℚ) : ℤ := ∑ i ∈ X.live t, v i j

structure Progress (v u : ι → δ → ℤ) : Prop where
  nonneg : ∀ i j, 0 ≤ u i j
  sums : ∀ i, ∑ j, u i j = ∑ j, v i j
  zero : ∀ i j, v i j = 0 → u i j = 0
  even : ∀ i j, v i j % 2 = 0 → u i j % 2 = 0

def Done (v : ι → δ → ℤ) (a b : δ) : Prop :=
  ∀ i, v i a % 2 = 0 ∨ v i b % 2 = 0

omit [DecidableEq ι] [DecidableEq δ] [Fintype ι] in
theorem Progress.trans {v u w : ι → δ → ℤ} (h : Progress v u) (k : Progress u w) :
    Progress v w :=
  ⟨k.nonneg, fun i => (k.sums i).trans (h.sums i),
    fun i j he => k.zero i j (h.zero i j he), fun i j he => k.even i j (h.even i j he)⟩

omit [DecidableEq ι] [DecidableEq δ] [Fintype ι] in
theorem Progress.done {v u : ι → δ → ℤ} (h : Progress v u) {a b : δ} (hd : Done v a b) :
    Done u a b :=
  fun i => (hd i).imp (h.even i a) (h.even i b)

private theorem subset_signs (I : Finset ι) :
    ∃ s : ι → ℤ, (∀ i ∈ I, s i = 1 ∨ s i = -1) ∧ (∀ i ∉ I, s i = 0) ∧
      ∀ t, |∑ i ∈ X.live t, s i| ≤ 1 := by
  obtain ⟨s, hs, hd⟩ := Signs.interval_signs X I
  refine ⟨fun i => if i ∈ I then s i else 0, ?_, ?_, ?_⟩
  · intro i hi
    simpa [hi] using hs i hi
  · intro i hi
    simp [hi]
  · intro t
    have he : ∑ i ∈ X.live t, (if i ∈ I then s i else 0) =
        ∑ i ∈ I, (if X.Active i t then s i else 0) := by
      rw [← sum_filter, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext i
      simp [and_comm]
    rw [he]
    exact hd t

theorem single_pair (v : ι → δ → ℤ) (hn : ∀ i j, 0 ≤ v i j) {a b : δ} (hne : a ≠ b) :
    ∃ u, Progress v u ∧ Done u a b ∧
      ∀ j t, |amount X u j t - amount X v j t| ≤ (if j = a ∨ j = b then 1 else 0) := by
  let I := univ.filter fun i => v i a % 2 = 1 ∧ v i b % 2 = 1
  obtain ⟨s, hs, hzero, hd⟩ := subset_signs X I
  let u := fun i j => v i j + ((if j = a then s i else 0) - (if j = b then s i else 0))
  have he (i : ι) (hi : i ∉ I) (j : δ) : u i j = v i j := by simp [u, hzero i hi]
  have change (i : ι) (hi : i ∈ I) (j : δ) (hj : j = a ∨ j = b) :
      0 ≤ u i j ∧ u i j % 2 = 0 ∧ v i j ≠ 0 ∧ v i j % 2 ≠ 0 := by
    obtain ⟨ha, hb⟩ := (mem_filter.mp hi).2
    have hsign := hs i hi
    rcases hj with rfl | rfl
    · have hp := hn i j
      simp [u, hne]; omega
    · have hp := hn i j
      simp [u, Ne.symm hne]; omega
  have keep (i : ι) (j : δ) (h : ¬ (i ∈ I ∧ (j = a ∨ j = b))) : u i j = v i j := by
    by_cases hi : i ∈ I
    · obtain ⟨ha, hb⟩ := not_or.mp (fun h' => h ⟨hi, h'⟩)
      simp [u, ha, hb]
    · exact he _ hi _
  refine ⟨u, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    by_cases h : i ∈ I ∧ (j = a ∨ j = b)
    · exact (change i h.1 j h.2).1
    · rw [keep i j h]; exact hn i j
  · intro i
    simp [u, sum_add_distrib, sum_sub_distrib]
  · intro i j h
    rw [keep i j (fun h' => (change i h'.1 j h'.2).2.2.1 h), h]
  · intro i j h
    rw [keep i j (fun h' => (change i h'.1 j h'.2).2.2.2 h), h]
  · intro i
    by_cases hi : i ∈ I
    · exact Or.inl (change i hi a (Or.inl rfl)).2.1
    · rw [he _ hi, he _ hi]
      simp only [I, mem_filter, mem_univ, true_and] at hi
      omega
  · intro j t
    by_cases ha : j = a
    · subst j
      simpa [amount, u, hne, sum_add_distrib] using hd t
    by_cases hb : j = b
    · subst j
      simpa [amount, u, ha, sum_add_distrib, sum_neg_distrib] using hd t
    · simp [amount, u, ha, hb]

def degree (P : Finset (δ × δ)) (j : δ) : ℕ := (P.filter fun p => j = p.1 ∨ j = p.2).card

omit [Fintype δ] in
theorem degree_insert {P : Finset (δ × δ)} {p : δ × δ} (hp : p ∉ P) (j : δ) :
    (degree (insert p P) j : ℤ) = degree P j + (if j = p.1 ∨ j = p.2 then 1 else 0) := by
  unfold degree
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
    simp
  · simp

theorem visit (v : ι → δ → ℤ) (hn : ∀ i j, 0 ≤ v i j)
    (P : Finset (δ × δ)) (hp : ∀ p ∈ P, p.1 ≠ p.2) :
    ∃ u, Progress v u ∧ (∀ p ∈ P, Done u p.1 p.2) ∧
      ∀ j t, |amount X u j t - amount X v j t| ≤ degree P j := by
  induction P using Finset.induction_on with
  | empty => exact ⟨v, ⟨hn, fun _ => rfl, fun _ _ h => h, fun _ _ h => h⟩,
      by simp, by simp [degree]⟩
  | @insert p P hnot ih =>
    obtain ⟨u, hu, hdone, hub⟩ := ih (fun q hq => hp q (mem_insert_of_mem hq))
    obtain ⟨w, hw, hwD, hwb⟩ := single_pair X u hu.nonneg (hp p (mem_insert_self _ _))
    refine ⟨w, hu.trans hw, ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq'
      · exact hwD
      · exact hw.done (hdone q hq')
    · intro j t
      rw [degree_insert hnot]
      have := abs_le.mp (hub j t)
      have := abs_le.mp (hwb j t)
      rw [abs_le]
      constructor <;> omega

/-- Order the labels arbitrarily to avoid a second visit to the same pair. -/
noncomputable def pairs (δ : Type) [Fintype δ] : Finset (δ × δ) :=
  univ.filter fun p => Fintype.equivFin δ p.1 < Fintype.equivFin δ p.2

omit [DecidableEq δ] in
theorem mem_pairs {a b : δ} : (a, b) ∈ pairs δ ↔ Fintype.equivFin δ a < Fintype.equivFin δ b := by
  simp [pairs]

theorem degree_le (j : δ) : degree (pairs δ) j ≤ Fintype.card δ := by
  let other : δ × δ → δ := fun p => if p.1 = j then p.2 else p.1
  unfold degree
  rw [← card_univ]
  apply Finset.card_le_card_of_injOn other (fun _ _ => mem_univ _)
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq he
  obtain ⟨hp', hab⟩ := mem_filter.mp hp
  obtain ⟨hq', hcd⟩ := mem_filter.mp hq
  have ha := mem_pairs.mp hp'
  have hc := mem_pairs.mp hq'
  change j = a ∨ j = b at hab
  change j = c ∨ j = d at hcd
  have hab' : a ≠ b := fun h => ha.ne (congrArg _ h)
  have hcd' : c ≠ d := fun h => hc.ne (congrArg _ h)
  rcases hab with rfl | rfl <;> rcases hcd with h | h <;> subst_vars <;>
    simp [other, *] at he ⊢
  all_goals first | assumption | (subst_vars; exact False.elim (lt_asymm ha hc))

omit [DecidableEq ι] [Fintype ι] in
private theorem even_row (u : δ → ℤ) (hs : (∑ j, u j) % 2 = 0)
    (hd : ∀ a b, (a, b) ∈ pairs δ → u a % 2 = 0 ∨ u b % 2 = 0) (j : δ) :
    u j % 2 = 0 := by
  by_contra h
  have hother (b : δ) (hb : b ∈ univ.erase j) : u b = 2 * (u b / 2) := by
    have hne := (mem_erase.mp hb).1
    have he : u b % 2 = 0 := by
      rcases lt_or_gt_of_ne ((Fintype.equivFin δ).injective.ne hne) with he | he
      · exact (hd b j (mem_pairs.mpr he)).resolve_right h
      · exact (hd j b (mem_pairs.mpr he)).resolve_left h
    omega
  have he : ∑ b ∈ univ.erase j, u b = 2 * ∑ b ∈ univ.erase j, u b / 2 := by
    rw [mul_sum]
    exact sum_congr rfl hother
  rw [← sum_erase_add _ _ (mem_univ j), he] at hs
  omega

theorem make_even (v : ι → δ → ℤ) (hn : ∀ i j, 0 ≤ v i j)
    (hs : ∀ i, (∑ j, v i j) % 2 = 0) :
    ∃ u, Progress v u ∧ (∀ i j, u i j % 2 = 0) ∧
      ∀ j t, |amount X u j t - amount X v j t| ≤ (Fintype.card δ : ℤ) := by
  have hne : ∀ p ∈ pairs δ, p.1 ≠ p.2 := by
    rintro ⟨a,b⟩ h
    exact fun e => (mem_pairs.mp h).ne (congrArg _ e)
  obtain ⟨u, hu, hd, he⟩ := visit X v hn (pairs δ) hne
  refine ⟨u, hu, fun i => even_row (u i) (by rw [hu.sums, hs]) ?_, ?_⟩
  · exact fun a b h => hd _ h i
  · exact fun j t => (he j t).trans (by exact_mod_cast degree_le j)

end DSA.Sweep.Pairs
