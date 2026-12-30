/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectCollect
public import DSA.ProjectParams

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The depth charged to a retained tile is its exact contribution
from the fixed positions. Counts for a given contribution, followed
by one geometric sum, bound the whole recursion tree. -/

variable {F A B G T K S : Finset Seg} {R I : Seg} {C : Finset ℚ} {p : Params} {k : ℕ}

theorem depth_le {x : ℚ} (h : G ⊆ F) : depth G x ≤ depth F x :=
  card_le_card (filter_subset_filter _ h)

theorem Tiling.depth_drop (ht : Tiling R C T) (ha : endpoints A ⊆ C)
    (hi : I ∈ T) (hf : A ⊆ F) (hd : ∀ x, depth F x ≤ k)
    (hg : G ⊆ F \ A) (hs : ∀ J ∈ G, Contains I J) (x : ℚ) :
    depth G x ≤ k - depth A I.1 := by
  by_cases hx : covers I x
  · have hh : Disjoint (G.filter (covers · x)) (A.filter (covers · I.1)) :=
      disjoint_left.mpr fun _ hj hj' =>
        (mem_sdiff.mp (hg (mem_filter.mp hj).1)).2 (mem_filter.mp hj').1
    have hu : (G.filter (covers · x)) ∪ (A.filter (covers · I.1)) ⊆ F.filter (covers · x) := by
      intro J hj
      rcases mem_union.mp hj with hj|hj
      · obtain ⟨hj,hx⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨(mem_sdiff.mp (hg hj)).1,hx⟩
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      have hh := ht.fixed hi (ha (left_endpoint hj)) (ha (right_endpoint hj))
        (overlap_of_point hc ⟨le_rfl,ht.valid I hi⟩)
      exact mem_filter.mpr ⟨hf hj,covers_sub hx hh⟩
    apply Nat.le_sub_of_add_le
    unfold depth
    rw [← card_union_of_disjoint hh]
    exact (card_le_card hu).trans (hd _)
  have he : G.filter (covers · x) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun J hj => hx ?_
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    exact covers_sub hx (hs _ hj)
  simp [depth,he]

theorem Params.shallow_count {a j : ℕ} (p : Params) (ha : a*p.η ≤ (p.q:ℚ))
    (hj : 0 < j) : 1+2*a*p.C^(j+1) ≤ p.J^j := by
  have hc : 1 ≤ (p.C:ℚ) := by exact_mod_cast p.Cp
  have hJ : 4*(p.q:ℚ)*p.C^2 ≤ p.J*p.η := (div_le_iff₀ p.ηp).mp (Nat.le_ceil _)
  have hq := one_le_mul_of_one_le_of_one_le p.q1 (one_le_pow₀ (n := 2) hc)
  have hjc : p.C ≤ p.J := by
    have hh := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℚ) p.J) p.η1
    have ht : (p.C:ℚ) ≤ p.J := by
      nlinarith [mul_le_mul_of_nonneg_right p.q1 (sq_nonneg (p.C:ℚ))]
    exact_mod_cast ht
  have base : 1+2*a*p.C^2 ≤ p.J := by
    have hh : 1+2*(a:ℚ)*p.C^2 ≤ p.J := by
      apply le_of_mul_le_mul_right _ p.ηp
      linarith [p.η1,mul_le_mul_of_nonneg_right ha (sq_nonneg (p.C:ℚ))]
    exact_mod_cast hh
  induction j,hj using Nat.le_induction with
  | base => simpa only [pow_one] using base
  | succ j _ ih =>
    rw [pow_succ p.J,pow_succ p.C (j+1)]
    calc
      _ ≤ (1+2*a*p.C^(j+1))*p.C := by
        rw [add_mul,one_mul,← mul_assoc]
        exact Nat.add_le_add_right p.Cp _
      _ ≤ _ := Nat.mul_le_mul ih hjc

theorem Tiling.shallow_count (ht : Tiling R (endpoints A) T)
    (hv : Valid F R.1 R.2 p.q)
    (hp : Protected F S A B R.1 R.2 p.q p.r p.b)
    (hs : S.card*p.η ≤ (p.q:ℚ)) (j : ℕ) :
    ((retained T A).filter fun I => depth A I.1 - 1 = j).card ≤ p.J^(j+1) := by
  refine le_trans (hp.shallow _ (j+1) (by omega) ?_ ?_) (p.shallow_count hs (by omega))
  · intro I hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    refine ⟨ht.valid I hi,?_,hd,by omega⟩
    rcases ht.start _ hi with he|he
    · obtain ⟨J,hj⟩ := card_pos.mp hd
      obtain ⟨hj,hc⟩ := mem_filter.mp hj
      rw [← le_antisymm hc.1 (he.trans_le (hv.1 J (hp.fixed hj)).1)]
      exact left_endpoint hj
    exact he
  intro I hi J hj
  exact ht.left_inj ((mem_filter.mp (mem_filter.mp hi).1).1)
    ((mem_filter.mp (mem_filter.mp hj).1).1)

def geom (J k : ℕ) := ∑ j ∈ range k, J^(j+1)*(4*J)^(k-(j+1))

theorem geom_bound {J : ℕ} (hp : 0 < J) (k : ℕ) : 3 * geom J k + 1 ≤ (4*J)^k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    have recu : geom J (k+1) = J*geom J k + J*(4*J)^k := by
      rw [geom,sum_range_succ',geom,mul_sum]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.zero_add,pow_one]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ' J (j+1),mul_assoc]
    rw [recu,pow_succ']
    linarith [Nat.mul_le_mul_left J ih]

theorem Tiling.total_count (ht : Tiling R (endpoints A) T)
    (hv : Valid F R.1 R.2 p.q)
    (hp : Protected F S A B R.1 R.2 p.q p.r p.b)
    (hs : S.card*p.η ≤ (p.q:ℚ)) (hd : ∀ x, depth F x ≤ k) :
    (∑ I ∈ retained T A, (4*p.J)^(k-depth A I.1)) + 1 ≤ (4*p.J)^k := by
  have hh : Set.MapsTo (fun I : Seg => depth A I.1 - 1)
      (retained T A : Set Seg) (range k : Set ℕ) := by
    intro I hi
    have hp' : 0 < depth A I.1 := (mem_filter.mp hi).2
    have := (depth_le hp.fixed).trans (hd I.1)
    exact mem_range.mpr (by dsimp; omega)
  have hg : (∑ I ∈ retained T A, (4*p.J)^(k-depth A I.1)) ≤ geom p.J k := by
    rw [← sum_fiberwise_of_maps_to hh]
    refine sum_le_sum fun j _ => ?_
    calc
      _ = ∑ _I ∈ (retained T A).filter (fun I => depth A I.1 - 1 = j),
          (4*p.J)^(k-(j+1)) := by
        apply sum_congr rfl
        intro I hi
        have h1 := (mem_filter.mp hi).2
        have h2 : 0 < depth A I.1 := (mem_filter.mp (mem_filter.mp hi).1).2
        rw [show depth A I.1 = j+1 by omega]
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (ht.shallow_count hv hp hs j)
  have := geom_bound p.Jp k
  omega

end
end DSA.Project
