/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueuePrepared

@[expose] public section

namespace DSA.Queue.Global
open Machine Layer Finset
open Machine.Boxing (Item item)

/-! The additional rows occupy a rational strip whose height is at
most the original peak divided by 16d. Different height classes are
placed consecutively in increasing order. -/

variable {q : Task} {a b : ℚ}

theorem Ready.cost_nonneg (h : Ready q) (ha : a ∈ classes q) : 0 ≤ cost q a :=
  mul_nonneg (Nat.cast_nonneg _) (h.pos _ ha).le

theorem Ready.cost_bound (h : Ready q) (ha : a ∈ classes q) :
    cost q a * steps q ≤ 4 * peak q.2 := by
  have ha' := h.pos _ ha
  have hu : (capacity (plan q a) (steps q) : ℚ) * steps q ≤ 4 * (⌊peak q.2/a⌋₊ : ℚ) := by
    exact_mod_cast budget (plan q a)
  have he := (le_div_iff₀ ha').mp (Nat.floor_le (div_nonneg h.peak_nonneg ha'.le))
  rw [cost,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hu ha'.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (by norm_num))

theorem total_sum (q : Task) : total q = ∑ a ∈ (classes q).toFinset, cost q a :=
  (List.sum_toFinset _ (classes_nodup _)).symm

theorem Ready.total_nonneg (h : Ready q) : 0 ≤ total q := by
  rw [total_sum]
  exact sum_nonneg fun _ ha => h.cost_nonneg (List.mem_toFinset.mp ha)

theorem Ready.total_bound (h : Ready q) : total q ≤ peak q.2 / (16*q.1) := by
  have hd : (0 : ℚ) < q.1 := by exact_mod_cast h.parameter
  have hk : (0 : ℚ) < (classes q).length := by exact_mod_cast h.nonempty
  have hs : total q * steps q ≤ (classes q).length * (4 * peak q.2) := by
    rw [total_sum,sum_mul]
    apply (sum_le_sum (g := fun _ => 4 * peak q.2)
      (fun a ha => h.cost_bound (List.mem_toFinset.mp ha))).trans
    simp [List.toFinset_card_of_nodup (classes_nodup _)]
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0 : ℚ) < 4 * (classes q).length by positivity)
  rw [steps] at hs
  push_cast at hs
  linarith

def prior (q : Task) (a : ℚ) := (classes q).toFinset.filter fun b => b < a

theorem preceding_sum (q : Task) (a : ℚ) : preceding q a = ∑ b ∈ prior q a, cost q b := by
  rw [preceding,← List.sum_toFinset _ ((classes_nodup q).filter _),List.toFinset_filter]
  simp [prior]

theorem Ready.preceding_nonneg (h : Ready q) (a : ℚ) : 0 ≤ preceding q a := by
  rw [preceding_sum]
  exact sum_nonneg fun _ ha => h.cost_nonneg (List.mem_toFinset.mp (mem_filter.mp ha).1)

theorem Ready.preceding_le (h : Ready q)
    {S : Finset ℚ} (hs : S ⊆ (classes q).toFinset) (hu : a ∈ S) (hv : prior q a ⊆ S) :
    preceding q a + cost q a ≤ ∑ b ∈ S, cost q b := by
  rw [preceding_sum,add_comm,← sum_insert (show a ∉ prior q a by simp [prior])]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset hu hv)
    (fun _ hb _ => h.cost_nonneg (List.mem_toFinset.mp (hs hb)))

theorem Ready.preceding_total (h : Ready q) (ha : a ∈ classes q) :
    preceding q a + cost q a ≤ total q := by
  rw [total_sum]
  exact h.preceding_le (Subset.refl _) (List.mem_toFinset.mpr ha) (filter_subset _ _)

theorem Ready.preceding_mono (h : Ready q) (ha : a ∈ classes q) (hab : a < b) :
    preceding q a + cost q a ≤ preceding q b := by
  rw [preceding_sum q b]
  exact h.preceding_le (filter_subset _ _) (mem_filter.mpr ⟨List.mem_toFinset.mpr ha,hab⟩)
    (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,((mem_filter.mp hx).2).trans hab⟩)

end DSA.Queue.Global
