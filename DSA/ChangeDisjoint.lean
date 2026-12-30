/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeStab
public import DSA.ChangeMain

@[expose] public section

/-!
# Disjoint small-medium intersections as a packing-independent parameter
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


def first (X : Instance ι) (e : ι × ι) := max (X.start e.1) (X.start e.2)
def last (X : Instance ι) (e : ι × ι) := min (X.stop e.1) (X.stop e.2)

def edges (X : Instance ι) (A S : Finset ι) (x z : ℚ) :=
  let V := view X A x z
  (V ×ˢ V).filter fun e => X.Meet e.1 e.2 ∧ bit S e.1 ≠ bit S e.2

def DisjointBound (X : Instance ι) (A S : Finset ι) (r : ℕ) :=
  ∀ x z, x ≤ z → ∀ J ⊆ edges X A S x z, Stabbing.Apart (first X) (last X) J → J.card ≤ r

variable {k r : ℕ}

theorem DisjointBound.slots (h : DisjointBound X A S r) {x z : ℚ} (hx : x ≤ z) :
    ∃ T : Finset ℚ, T.card ≤ r ∧
      ∀ i ∈ view X A x z, ∀ j ∈ view X A x z, X.Meet i j → bit S i ≠ bit S j →
      ∃ t ∈ T, X.Active i t ∧ X.Active j t := by
  have hv : ∀ e ∈ edges X A S x z, first X e < last X e := by
    intro e he
    have hm := (mem_filter.mp he).2.1
    exact max_lt (lt_min (X.valid _) hm.1) (lt_min hm.2 (X.valid _))
  obtain ⟨J,hj,ha,T,ht,he⟩ := Stabbing.greedy hv
  refine ⟨T,he.trans_le (h _ _ hx _ hj ha),?_⟩
  intro i hi j hj hm hd
  obtain ⟨t,ht,hh⟩ := ht (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hm,hd⟩)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh.1
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hh.2
  exact ⟨t,ht,⟨h₁,h₃⟩,h₂,h₄⟩

theorem disjointint {K : Finset ι} (hy : X.Fits y H) (h : Single X y A S k) (hs : A ⊆ K)
    (hr : DisjointBound X K S r) : Double X y A (change S) (↑(k*r:ℕ)) := by
  intro x z hx
  obtain ⟨T,hT,ht⟩ := hr.slots hx
  let p := fun t => Classical.choice (profile hy h t)
  let score := fun i => ∑ t ∈ T, ((p t).z i:ℝ)
  refine Potential.budget ⟨score,?_,?_⟩
  · intro i _
    refine ⟨sum_nonneg fun _ _ => Nat.cast_nonneg _,?_⟩
    have hh := sum_le_card_nsmul T (fun t => ((p t).z i:ℝ)) (k:ℝ)
      (fun t _ => Nat.cast_le.mpr ((p t).bound i))
    rw [nsmul_eq_mul] at hh
    exact hh.trans (by exact_mod_cast (show T.card*k ≤ k*r by
      rw [mul_comm]; exact Nat.mul_le_mul_left k hT))
  · intro i hi j hj ha
    have hm (t : ℚ) : ((p t).z i:ℝ) ≤ (p t).z j := Nat.cast_le.mpr ((p t).mono _ _ ha.2.le)
    by_cases he : bit S i = bit S j
    · rw [change,ite_eq_left he,add_zero]
      exact sum_le_sum fun t _ => hm t
    · have hsub : view X A x z ⊆ view X K x z := filter_subset_filter _ hs
      obtain ⟨t,ht',hi',hj'⟩ := ht _ (hsub hi) _ (hsub hj) ha.1 he
      have hh := (p t).strict i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hi' hj' ha.2.le he
      have he' : ((p t).z i:ℝ)+1 ≤ (p t).z j := by exact_mod_cast hh
      unfold score
      rw [change,ite_eq_right he,← sum_erase_add _ _ ht',← sum_erase_add T
        (fun t => ((p t).z j:ℝ)) ht',add_assoc]
      exact add_le_add (sum_le_sum fun t _ => hm t) he'

namespace Scale

variable [Fintype ι] {p : Params} {s b : ℕ} {q : Scale p s b}

def nonlarge (q : Scale p s b) (X : Instance ι) := univ.filter fun i => X.height i ≤ q.v

theorem disjointint (hy : X.Fits y H) (hH : 1 ≤ H)
    (h : ∀ n, Single X y (q.items X y n) (small p X) k)
    (hr : DisjointBound X (q.nonlarge X) (small p X) r) (hb : k*r ≤ b) :
    benchmark p X ≤ (1+p.a)*H := by
  apply twoslots (q := q) hy hH
  intro n x z hx
  have hs : q.items X y n ⊆ q.nonlarge X := fun i hi => mem_filter.mpr ⟨mem_univ _,(q.mem.mp hi).2⟩
  exact (Change.disjointint hy (h n) hs hr _ _ hx).mono (Nat.cast_le.mpr hb)

end Scale
end
end DSA.Batch.Change
