/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinRounded
public import DSA.JoinDepth
public import DSA.JoinPromote

@[expose] public section

/-!
# Specializing the power-of-two plan to the rounded sweep

Each nonempty queue has one common exponent, the least one
cutting its rounded height down to λ if marked, zero otherwise.
The maximum exponent of any used queue is bounded by the same
integer ℓ, including all hull queues.
-/
namespace DSA.Join.BatchPair
open Finset Batch Copies
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {X : Instance ι}
    {p : Params} (R : Queues X p κ)

def marked (p : Params) (X : Instance ι) := univ.filter fun i => X.height i ≤ cutoff p

omit [DecidableEq ι] in
@[simp] theorem mem {i : ι} : i ∈ marked p X ↔ X.height i ≤ cutoff p := by simp [marked]

omit [DecidableEq ι] in
theorem include_small : small p X ⊆ marked p X :=
  fun _ hi => mem.mpr (((mem_filter.mp hi).2.trans p.uv).trans (small_cut p))

theorem objects_marked : Transport.marked R.family (marked p X) = marked p R.family.objects := by
  ext i
  cases i with
  | inl i => rw [Transport.individual,mem,mem]; rfl
  | inr b => exact iff_of_true (Transport.all_boxes _ _) (mem.mpr (small_cut p))

theorem min_height (i) : p.u ≤ (upper R).height i := (R.large i).trans (rounding R i).1

theorem marked_bound {i} (hi : i ∈ marked p R.family.objects) :
    (upper R).height i ≤ 2*cutoff p := by
  apply (rounding R i).2.trans
  exact mul_le_mul (by linarith [p.lim]) (mem.mp hi) (R.family.objects.pos i).le (by norm_num)

noncomputable def initial (q : κ) :=
  univ.sup (fun i : R.family.Object =>
    if tag R i = q ∧ i ∈ marked p R.family.objects then level p ((upper R).height i) else 0)

theorem used {q} (hq : 0 < initial R q) : ∃ i, tag R i = q := by
  by_contra! h
  exact hq.not_ge (Finset.sup_le fun i _ => by simp [h i])

theorem initial_eq (hc : Queue.Compatible X R.tag) (i) :
    initial R (tag R i) =
      if i ∈ marked p R.family.objects then level p ((upper R).height i) else 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases hj : tag R j = tag R i
    · have h₁ := (ordered R hc _ _ hj).1
      have h₂ := (upper_compatible R hc _ _ hj).1
      simp [hj,h₁,h₂]
    · simp [hj]
  · unfold initial
    apply le_trans _ (le_sup (s := univ) (mem_univ i))
    simp

theorem initial_le (q) : initial R q ≤ depth p := by
  apply Finset.sup_le
  intro i _
  split
  · rename_i h
    exact Nat.clog_mono_right _ (Nat.ceil_mono
      (div_le_div_of_nonneg_right (marked_bound R h.2) (half_pos p).le))
  · exact Nat.zero_le _

theorem steps : ∑ r, initial R r ≤ p.Q * depth p := by
  apply (sum_le_card_nsmul _ _ (depth p) fun q _ => initial_le R q).trans
  rw [card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ R.bound

theorem plan (hc : Queue.Compatible X R.tag) (hx : X.peak = 1) :
    Plan (upper R) (tag R) (initial R) p.u (cutoff p) (half p) where
  compatible := upper_compatible R hc
  positive := p.up
  ratio := p.uv.trans (small_cut p)
  floor := half_pos p
  minimum := min_height R
  marked i hi := by
    rw [initial_eq R hc i] at hi
    split at hi
    · exact marked_bound R (by assumption)
    · contradiction
  copies i := by
    rw [each,initial_eq R hc]
    split
    · exact (first p (min_height R i)).2.1.le
    · rw [pow_zero,div_one,half]
      linarith [min_height R i,p.up]
  used _ := used R
  low := hx ▸ expansion_peak (expand R)
  high := upper_le R hx.le

noncomputable def nominal := refineBy R.family.objects (tag R) (initial R)
noncomputable def lower := refineBy (upper R) (tag R) (initial R)

omit [DecidableEq ι] in
theorem small_iff (i : ι) : i ∈ Batch.small p X ↔ X.height i ≤ p.u := by simp [Batch.small]

theorem nominal_small (hc : Queue.Compatible X R.tag) (i) :
    i ∈ small p (nominal R) ↔ i.1 ∈ marked p R.family.objects := by
  have hh := rounding R i.1
  rw [small_iff]
  change each R.family.objects (tag R) (initial R) i.1 ≤ p.u ↔ _
  rw [each,initial_eq R hc]
  split
  · rename_i hi
    refine iff_of_true ?_ hi
    apply (div_le_div_of_nonneg_right hh.1 (by positivity)).trans
    apply (first p (min_height R i.1)).2.2.trans
    unfold half
    linarith [p.up]
  · rename_i hi
    rw [pow_zero,div_one]
    exact iff_of_false (fun h => hi (mem.mpr (h.trans (p.uv.trans (small_cut p))))) hi

theorem rounded_cost : opt (lower R) ≤ (1+(p.a:ℝ))*opt (nominal R) := by
  obtain ⟨_,hy⟩ := opt_feasible (nominal R)
  have := Rat.cast_pos (K := ℝ) |>.mpr p.pos
  apply opt_le
  refine ⟨_,hy.dilate (by positivity) (fun _ _ h => h) (fun i => ?_)⟩
  have hh := div_le_div_of_nonneg_right (rounding R i.1).2
    (by positivity : 0 ≤ (2:ℚ) ^ initial R (tag R i.1))
  rw [mul_div_assoc] at hh
  simpa [lower,nominal,refineBy,each] using (Rat.cast_le (K := ℝ)).mpr hh

end DSA.Join.BatchPair
