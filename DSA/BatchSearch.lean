/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchQueues

@[expose] public section

/-!
# Search against the infimum of all real comparisons

The program sees only the input labels, the numerical parameters and
the queue data. The cost estimate counts candidate extensions.
-/
namespace DSA.Batch.Queues
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {X : Instance ι} {p : Params} (R : Queues X p κ)

theorem large (o : R.family.Object) : p.u ≤ R.family.objects.height o := by
  rcases o with i|b
  · have hh : ¬ X.height i ≤ p.u := fun h => i.property (mem_filter.mpr ⟨mem_univ _,h⟩)
    exact (lt_of_not_ge hh).le
  · exact p.uv

theorem peak (h : X.peak ≤ 1) : R.family.objects.peak ≤ 2 := by
  have hh : (Fintype.card κ:ℚ)*p.V ≤ p.a/32 := by
    apply (p.qv R.bound).trans
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right p.pos.le p.wl) (by norm_num)
  exact R.family.peak (Rat.cast_nonneg.mpr p.pos.le)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr hh) h

theorem placement {H Z : ℝ} {ρ : Type} [Fintype ρ]
    (C : Comparison X (small p X) p.W H Z ρ) :
    R.family.objects.Feasible ((1+3*(p.a:ℝ))*(H+Z)) :=
  R.family.feasible C (Rat.cast_nonneg.mpr p.pos.le)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr p.lim)
    (Rat.cast_pos.mpr p.wp) (by exact_mod_cast p.wl) (Rat.cast_pos.mpr p.vp)
    (by simpa using (Rat.cast_le (K := ℝ)).mpr (p.qv R.bound))

theorem surjective : Function.Surjective R.owner := by
  rintro (i|⟨q,j⟩)
  · exact ⟨i.val,by simp [owner,i.property]⟩
  · obtain ⟨i,hi,_⟩ := (R.line q).hulls.first j
    obtain ⟨hs,he⟩ := (R.mem i q).mp ((R.line q).sub _ _ hi)
    subst q
    have hu : (R.line (R.tag i)).owner i (R.included i hs) = j := by
      by_contra hn
      exact disjoint_left.mp ((R.line (R.tag i)).line.dis _ _ hn)
        ((R.line _).member i (R.included i hs)) hi
    refine ⟨i,?_⟩
    rw [owner,dite_eq_left hs,hu]

variable [DecidableEq κ]

def labels (xs : List ι) := (xs.map R.owner).dedup

theorem complete {xs : List ι} (h : ∀ i, i ∈ xs) (o : R.family.Object) :
    o ∈ R.labels xs := by
  obtain ⟨i,rfl⟩ := R.surjective o
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨i,h i,rfl⟩)

def search (xs : List ι) :=
  (solve R.family.objects p.gp (R.labels xs)).map fun z =>
    (z.1,Sweep.expand 1 R.owner R.bottom z.2)

theorem search_spec {xs : List ι} (hc : ∀ i, i ∈ xs) (h : X.peak ≤ 1) :
    (∃ (A : ℚ) (y : ι → ℚ), R.search xs = some (A,y) ∧ X.Fits (fun i => (y i:ℝ)) A ∧
        (A:ℝ) ≤ (1+5*(p.a:ℝ))*benchmark p X) ∧
    trials p R.family.objects (R.labels xs) ≤ budget p.D * xs.length := by
  have hn : (R.labels xs).Nodup := List.nodup_dedup _
  constructor
  · obtain ⟨A,z,he,hz,hb⟩ := solve_spec R.family.objects p.gp p.a p.pos
      (fun i => mul_le_mul_of_nonneg_left (R.large i) p.pos.le) hn (R.complete hc)
    refine ⟨A,Sweep.expand 1 R.owner R.bottom z,by simp [search,he],?_,?_⟩
    · simpa only [one_mul] using R.expansion.restore hz
    · exact benchmark_bound p X (fun C => hb _ (R.placement C))
  · apply (trials_le p R.family.objects R.large (R.peak h) hn).trans
    exact Nat.mul_le_mul_left _ ((List.dedup_sublist _).length_le.trans_eq (List.length_map _))

end DSA.Batch.Queues
