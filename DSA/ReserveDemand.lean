/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveStability

/-!
# Geometric bound on the charges at a used gap

An envelope meeting a gap cannot pass an active earlier envelope on
either side. Bound the total charged height by the gap and its two
neighboring cells, then sum the overhang over a fixed pair of labels.
All sets here are sets of positive-width atoms. Mere contact at an
endpoint creates no common atom.
-/

@[expose] public section

namespace DSA.Reserve.Demand

open Finset

variable {A K I B : Type*} [LinearOrder A] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- At the slot under consideration each neighboring cell contains an
occupied atom, possibly different at another slot. -/
structure Guarded (gap left right : Finset A) (earlier : A → Prop) : Prop where
  convex : interval (gap ∪ left ∪ right)
  left_guard : ∃ l ∈ left, earlier l ∧ ∀ x ∈ gap, l ≤ x
  right_guard : ∃ r ∈ right, earlier r ∧ ∀ x ∈ gap, x ≤ r

variable {gap left right : Finset A} {earlier : A → Prop}

theorem Guarded.inside (h : Guarded gap left right earlier) {env : Finset A}
    (hc : interval env) (ht : ∃ x ∈ env, x ∈ gap)
    (hd : ∀ x ∈ env, ¬ earlier x) : env ⊆ gap ∪ left ∪ right := by
  obtain ⟨l,hl,el,h₁⟩ := h.left_guard
  obtain ⟨r,hr,er,h₂⟩ := h.right_guard
  obtain ⟨x,hx,hg⟩ := ht
  intro y hy
  have ly : l ≤ y := by
    by_contra! hlt
    exact hd l (hc hy hx hlt.le (h₁ _ hg)) el
  have yr : y ≤ r := by
    by_contra! hlt
    exact hd r (hc hx hy (h₂ _ hg) hlt.le) er
  exact h.convex (mem_union_left _ (mem_union_right _ hl)) (mem_union_right _ hr) ly yr

def width (w : A → K) (s : Finset A) := ∑ x ∈ s, w x

variable {w : A → K}

omit [LinearOrder A] in
theorem width_mono (hw : ∀ x, 0 ≤ w x) {s t : Finset A} (h : s ⊆ t) :
    width w s ≤ width w t :=
  sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hw x)

theorem union_bound (hw : ∀ x, 0 ≤ w x) (s t : Finset A) :
    width w (s ∪ t) ≤ width w s + width w t := by
  have hn : 0 ≤ ∑ x ∈ s ∩ t, w x := sum_nonneg fun x _ => hw x
  exact (le_add_of_nonneg_right hn).trans_eq sum_union_inter

/-- The disjoint envelopes of the charged requests are all contained in
the same guarded interval. The neighboring cells are paid for only once. -/
theorem Guarded.load (h : Guarded gap left right earlier)
    (hw : ∀ x, 0 ≤ w x) (jobs : Finset I) (env : I → Finset A) (height : I → K)
    (hc : ∀ i ∈ jobs, interval (env i))
    (ht : ∀ i ∈ jobs, ∃ x ∈ env i, x ∈ gap)
    (hd : ∀ i ∈ jobs, ∀ x ∈ env i, ¬ earlier x)
    (hsep : Set.PairwiseDisjoint (↑jobs) env)
    (hh : ∀ i ∈ jobs, height i ≤ width w (env i)) :
    ∑ i ∈ jobs, height i ≤ width w gap + (width w left + width w right) := by
  have sub : jobs.biUnion env ⊆ gap ∪ left ∪ right := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hx
    exact h.inside (hc i hi) (ht i hi) (hd i hi) hx'
  apply (sum_le_sum hh).trans
  unfold width
  rw [← sum_biUnion hsep, ← add_assoc]
  exact (width_mono hw sub).trans
    ((union_bound hw _ _).trans (add_le_add (union_bound hw _ _) le_rfl))

/-- Individual cell size test, with u the old threshold. -/
theorem Guarded.height (h : Guarded gap left right earlier) (hw : ∀ x, 0 ≤ w x)
    {env : Finset A} {height maxGap next β parent limit : K}
    (hc : interval env) (ht : ∃ x ∈ env, x ∈ gap) (hd : ∀ x ∈ env, ¬ earlier x)
    (hh : height ≤ width w env)
    (hg : width w gap ≤ maxGap) (hl : width w left ≤ next) (hr : width w right ≤ next)
    (hs : maxGap + 2*next ≤ β*parent) (hb : 0 ≤ β) (hm : parent ≤ limit) :
    height ≤ β * limit := by
  have h₁ := hh.trans (width_mono hw (h.inside hc ht hd))
  have h₂ := (union_bound hw (gap ∪ left) right).trans
    (add_le_add (union_bound hw gap left) le_rfl)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hb)
  linarith

/-- All used gaps of one label pair, with the assignments at one slot.
The same indexed family of gaps may have different active assignments
at different slots. -/
structure Family (A K I B : Type*) [LinearOrder A] [Field K] [LinearOrder K]
    (w : A → K) where
  gaps : Finset B
  gap : B → Finset A
  left : B → Finset A
  right : B → Finset A
  useful : B → Finset A
  earlier : A → Prop
  jobs : B → Finset I
  env : I → Finset A
  height : I → K
  guarded : ∀ b ∈ gaps, Guarded (gap b) (left b) (right b) earlier
  useful_sub : ∀ b ∈ gaps, useful b ⊆ gap b
  disjoint : Set.PairwiseDisjoint (↑gaps) gap
  convex : ∀ b ∈ gaps, ∀ i ∈ jobs b, interval (env i)
  touch : ∀ b ∈ gaps, ∀ i ∈ jobs b, ∃ x ∈ env i, x ∈ gap b
  avoid : ∀ b ∈ gaps, ∀ i ∈ jobs b, ∀ x ∈ env i, ¬ earlier x
  separate : ∀ b ∈ gaps, Set.PairwiseDisjoint (↑(jobs b)) env
  fits : ∀ b ∈ gaps, ∀ i ∈ jobs b, height i ≤ width w (env i)

namespace Family

variable (F : Family A K I B w)

def demand := ∑ b ∈ F.gaps, ∑ i ∈ F.jobs b, F.height i

def freed := ∑ b ∈ F.gaps, width w (F.useful b)

def waste := ∑ b ∈ F.gaps, width w (F.gap b \ F.useful b)

def overhang := ∑ b ∈ F.gaps, (width w (F.left b) + width w (F.right b))

theorem parts (hw : ∀ x, 0 ≤ w x) :
    F.demand ≤ F.freed + F.waste + F.overhang := by
  unfold demand freed waste overhang
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro b hb
  have eq : width w (F.useful b) + width w (F.gap b \ F.useful b) = width w (F.gap b) := by
    rw [add_comm]
    exact sum_sdiff (F.useful_sub b hb)
  rw [eq]
  exact (F.guarded b hb).load hw _ _ _ (F.convex b hb) (F.touch b hb)
    (F.avoid b hb) (F.separate b hb) (F.fits b hb)

theorem overhang_le [Fintype A] (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1)
    {e : K} (he : 0 ≤ e)
    (h : ∀ b ∈ F.gaps, width w (F.left b) + width w (F.right b) ≤ e * width w (F.gap b)) :
    F.overhang ≤ e := by
  apply (sum_le_sum h).trans
  unfold width
  rw [← mul_sum, ← sum_biUnion F.disjoint]
  have h₂ := (width_mono hw (subset_univ (F.gaps.biUnion F.gap))).trans h₁
  exact mul_le_of_le_one_right he h₂

/-- The same estimate applies either with the old-index width or with
the released width. -/
theorem bound [Fintype A] (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1)
    {e W : K} (he : 0 ≤ e)
    (h : ∀ b ∈ F.gaps, width w (F.left b) + width w (F.right b) ≤ e * width w (F.gap b))
    (homit : F.waste ≤ e) (huse : F.freed ≤ W) : F.demand ≤ W + 2*e := by
  linarith [F.parts hw,F.overhang_le hw h₁ he h]

end Family
end DSA.Reserve.Demand
