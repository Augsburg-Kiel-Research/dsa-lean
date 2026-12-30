/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchWindows
public import DSA.BoxSmall

@[expose] public section

/-!
# Temporal contact test

A contact can occur anywhere in the lifetime of the active small
request. The medium request need not be present at the charged slot.
We use all rational slots, with the finite reduction proved separately.
-/
namespace DSA.Batch.Contact
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] (p : Params) (X : Instance ι)

def medium := univ.filter fun i => p.u < X.height i ∧ X.height i < 2*p.W/p.a

def price (x : ι → ℝ) (s : Finset ι) := ∑ i ∈ s, (X.height i:ℝ)*x i

structure Test (x : ι → ℝ) (y : ℚ → ι → ℝ) (z : ℝ) : Prop where
  pos : 0 ≤ z
  jobs : ∀ i, 0 ≤ x i ∧ x i ≤ 1
  fees : ∀ t j, 0 ≤ y t j ∧ y t j ≤ 1
  contact : ∀ t, ∀ i ∈ active X (small p X) t, ∀ j ∈ medium p X, X.Meet i j →
    1 ≤ x i + x j + y t j
  slot : ∀ t, price X x (active X (small p X) t) + price X x (active X (medium p X) t) +
    2*(p.W:ℝ)*(∑ j ∈ medium p X, y t j) ≤ z

def values := {z : ℝ | ∃ x y, Test p X x y z}

def optimum := sInf (values p X)

theorem available : (values p X).Nonempty := by
  refine ⟨X.mass univ + X.mass univ,fun _ => 1,fun _ _ => 0,
    add_nonneg (X.mass_nonneg _) (X.mass_nonneg _),fun _ => ⟨zero_le_one,le_rfl⟩,
    fun _ _ => ⟨le_rfl,zero_le_one⟩,fun _ _ _ _ _ _ => by norm_num,?_⟩
  intro t
  simp only [price,mul_one,sum_const_zero,mul_zero,add_zero]
  exact add_le_add (X.mass_mono (subset_univ _)) (X.mass_mono (subset_univ _))

def boundary (m : Finset ι) (t : ℚ) := (medium p X \ m).filter fun j =>
  ∃ i ∈ active X (small p X \ m) t, X.Meet i j

def charge (m : Finset ι) (t : ℚ) :=
  total X (active X (small p X ∩ m) t) + total X (active X (medium p X ∩ m) t) +
    2*(p.W:ℝ)*((boundary p X m t).card:ℝ)

def marks (x : ι → ℝ) := univ.filter fun i => 1 ≤ 3*x i

variable {p X} {x : ι → ℝ} {y : ℚ → ι → ℝ} {z : ℝ}

theorem Test.marked (h : Test p X x y z) (s : Finset ι) (t : ℚ) :
    total X (active X (s ∩ marks x) t) ≤ 3*price X x (active X s t) := by
  unfold total price
  rw [mul_sum]
  have hs : active X (s ∩ marks x) t ⊆ active X s t :=
    filter_subset_filter _ inter_subset_left
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ =>
    mul_nonneg (by norm_num) (mul_nonneg (X.height_pos i).le (h.jobs i).1)))
  apply sum_le_sum
  intro i hi
  have he := (mem_filter.mp (mem_inter.mp (mem_filter.mp hi).1).2).2
  rw [mul_left_comm]
  exact le_mul_of_one_le_right (X.height_pos i).le he


theorem Test.cost (h : Test p X x y z) (t : ℚ) :
    charge p X (marks x) t ≤ 3*z := by
  have hs : boundary p X (marks x) t ⊆ medium p X :=
    (filter_subset _ _).trans sdiff_subset
  have hh : ((boundary p X (marks x) t).card:ℝ) ≤ 3*(∑ j ∈ medium p X, y t j) := by
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
      (fun j _ _ => mul_nonneg (by norm_num) (h.fees t j).1))
    have hc (A : Finset ι) : (A.card:ℝ) = ∑ _ ∈ A, (1:ℝ) := by simp
    rw [hc]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj,i,hi,hm⟩ := mem_filter.mp hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    have hp := h.contact t i (mem_filter.mpr ⟨hi,ht⟩) j hj hm
    simp [marks] at hi' hj'
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.slot t) (by norm_num : (0:ℝ) ≤ 3))
  rw [mul_add,mul_add,mul_left_comm 3 (2*(p.W:ℝ))]
  exact add_le_add (add_le_add (h.marked _ _) (h.marked _ _))
    (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (Rat.cast_nonneg.mpr p.wp.le)))

theorem exceptions (h : optimum p X ≤ (p.a:ℝ)/3) :
    ∃ m : Finset ι, ∀ t, charge p X m t ≤ p.a := by
  by_contra! hbad
  choose t ht using hbad
  obtain ⟨m,_,hm⟩ := exists_min_image (univ : Finset (Finset ι))
    (fun s => charge p X s (t s)) univ_nonempty
  have hl : charge p X m (t m)/3 ≤ optimum p X := by
    apply le_csInf (available p X)
    rintro z ⟨x,y,hz⟩
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<3),mul_comm]
    exact (hm (marks x) (mem_univ _)).trans (hz.cost _)
  linarith [ht m]

end
end DSA.Batch.Contact
