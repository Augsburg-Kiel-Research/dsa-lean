/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCopies

@[expose] public section

/-!
# Joining a smallest unfinished queue

Maintain a state below the initial exponent vector. Each step
lowers one coordinate and hence decreases the remaining step
count by exactly one. A global bound follows from estimates on
these steps alone.
-/

namespace DSA.Join.Copies
open Finset
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {X : Instance ι} {tag : ι → κ} {e g init : κ → ℕ} {u T l : ℚ} {q : κ}

/-- The size data are given in the original normalized units. -/
structure Plan (X : Instance ι) (tag : ι → κ) (init : κ → ℕ) (u T l : ℚ) : Prop where
  compatible : Queue.Compatible X tag
  positive : 0 < u
  ratio : u ≤ T
  floor : 0 < l
  minimum : ∀ i, u ≤ X.height i
  marked : ∀ i, 0 < init (tag i) → X.height i ≤ 2*T
  copies : ∀ i, l/2 ≤ each X tag init i
  used : ∀ r, 0 < init r → ∃ i, tag i = r
  low : 1 ≤ X.peak
  high : X.peak ≤ 2

def Next (X : Instance ι) (tag : ι → κ) (e g : κ → ℕ) (i : ι) :=
  Step e g (tag i) ∧ ∀ j, 0 < e (tag j) → each X tag e i ≤ each X tag e j

omit [Fintype ι] [Fintype κ] in
theorem Step.le (h : Step e g q) : g ≤ e := by
  intro r
  by_cases he : r = q
  · rw [he,h.drop]; exact Nat.le_succ _
  · rw [h.rest r he]

omit [Fintype ι] in
theorem Step.decrease (h : Step e g q) : ∑ r, e r = (∑ r, g r)+1 := by
  rw [← add_sum_erase _ e (mem_univ q),← add_sum_erase _ g (mem_univ q),h.drop]
  rw [sum_congr (s₂ := univ.erase q) rfl (fun r hr => h.rest r (mem_erase.mp hr).1)]
  exact Nat.add_right_comm _ _ _

omit [Fintype κ] in
theorem Plan.advance (h : Plan X tag init u T l) (he : e ≤ init) (hn : e ≠ 0) :
    ∃ i g, Next X tag e g i := by
  have hh : (univ.filter fun i => 0 < e (tag i)).Nonempty := by
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
    have hu : 0 < e r := Nat.pos_of_ne_zero hr
    obtain ⟨i,rfl⟩ := h.used _ (hu.trans_le (he r))
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨i,hi,hl⟩ := exists_min_image _ (each X tag e) hh
  have hp := (mem_filter.mp hi).2
  refine ⟨i,fun r => if r = tag i then e r - 1 else e r,⟨?_,?_⟩,
    fun j hj => hl _ (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  · simp [Nat.sub_add_cancel hp]
  · intro r hr
    simp [hr]

theorem Plan.accumulate (h : Plan X tag init u T l) {E : ℝ}
    (hs : ∀ e g i, e ≤ init → Next X tag e g i →
      opt (refineBy X tag g) ≤ opt (refineBy X tag e) + E) (he : e ≤ init) :
    opt X ≤ opt (refineBy X tag e) + ((∑ r, e r : ℕ):ℝ)*E := by
  induction e using WellFounded.induction (measure (fun g : κ → ℕ => ∑ r, g r)).wf with
  | h e ih =>
  by_cases hn : e = 0
  · subst e; simp [zero_opt]
  obtain ⟨i,g,hg⟩ := h.advance he hn
  have hl := hg.1.decrease
  have hh := ih g (show ∑ r, g r < ∑ r, e r by omega) (hg.1.le.trans he)
  rw [hl,Nat.cast_add,Nat.cast_one]
  linarith [hs e g i he hg]

omit [Fintype ι] [Fintype κ] in
theorem each_anti (X : Instance ι) (tag : ι → κ) (he : e ≤ init) (i : ι) :
    each X tag init i ≤ each X tag e i := by
  apply div_le_div_of_nonneg_left (X.pos i).le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (he _)

omit [Fintype κ] in
theorem Plan.scale_range (h : Plan X tag init u T l) (he : e ≤ init)
    {i} (hs : Next X tag e g i) :
    l/2 ≤ each X tag e i ∧ each X tag e i ≤ T ∧
    ∀ j, each X tag e i * u ≤ each X tag e j * T := by
  have ht := hs.1.drop
  have hT := h.positive.trans_le h.ratio
  have hk : each X tag e i ≤ T := by
    rw [each,div_le_iff₀ (by positivity)]
    apply (h.marked i (lt_of_lt_of_le (by omega) (he (tag i)))).trans
    have hp : (2:ℚ) ≤ 2^e (tag i) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 1 ≤ e (tag i) by omega)
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_right hp hT.le
  refine ⟨(h.copies i).trans (each_anti X tag he i),hk,fun j => ?_⟩
  rcases Nat.eq_zero_or_pos (e (tag j)) with hj|hj
  · have hh : u ≤ each X tag e j := by simpa [each,hj] using h.minimum j
    rw [mul_comm (each X tag e i)]
    exact mul_le_mul hh hk (by unfold each; exact div_nonneg (X.pos _).le (by positivity)) (h.positive.le.trans hh)
  · exact mul_le_mul (hs.2 j hj) h.ratio h.positive.le (by
      unfold each
      exact div_nonneg (X.pos _).le (by positivity))

end DSA.Join.Copies
