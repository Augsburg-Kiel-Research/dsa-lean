/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridFour
public import DSA.Hardness.GridCapacity

@[expose] public section

/-!
# Matching extraction at sixfold scale

No divisibility of job addresses or gap endpoints is required. Only the
demands and the required load are multiples of six.
-/

namespace DSA.Hardness.GridFour
open Finset Prefix

variable {m q L D : ℕ} {v W : Fin 3 → Fin m → Fin q} {A : Finset ℕ}

theorem missing {I : Type} [Fintype I] (S : Prefix I) {y : I → ℕ}
    (cap : Grid.Capacity (sixfold S) y A m D 84) (t : ℕ)
    (ht : (∑ i ∈ (sixfold S).input.live t, (sixfold S).height i) = m*84) :
    (univ.filter (fun p : ↥A =>
      (∑ i ∈ within ((sixfold S).input.live t) y 84 p, (sixfold S).height i) ≠ 84)).card ≤ D/6 := by
  let mass (p : ↥A) := ∑ i ∈ within ((sixfold S).input.live t) y 84 p, (sixfold S).height i
  have space (p : ↥A) : mass p + 6*(if mass p ≠ 84 then 1 else 0) ≤ 84 := by
    have le : mass p ≤ 84 := cap.inner t p
    have eq : mass p = 6*∑ i ∈ within ((sixfold S).input.live t) y 84 p, S.height i :=
      (Finset.mul_sum _ _ _).symm
    split <;> omega
  have h := sum_le_sum (s := univ) (fun p _ => space p)
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_coe, smul_eq_mul] at h
  have cover := (cap.partition_sum _ (sixfold S).height).trans ht
  have out := cap.outer t
  have size := cap.size
  rw [card_eq_sum_ones, sum_filter]
  unfold mass at h
  omega

theorem matching (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W) (hm : 0 < m)
    {y : (calendar v W L hm).Job → ℕ}
    (cap : Grid.Capacity (tests v W L hm) y A m D 84) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧
      q ≤ M.card + (m-A.card) + (42*L+11)*(D/6) := by
  let C := calendar v W L hm
  let S := tests v W L hm
  let time (j : ℕ) := C.checkpoint (2*j)
  let bad (j : ℕ) := univ.filter (fun p : ↥A =>
    (∑ i ∈ within (S.input.live (time j)) y 84 p, S.height i) ≠ 84)
  let failed := (range (42*L+11)).biUnion bad
  let B := univ \ failed
  have bound : failed.card ≤ (42*L+11)*(D/6) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun j hj =>
      missing C.tape cap (time j) (full hw L hm j (mem_range.mp hj)))).trans_eq ?_)
    rw [sum_const,card_range,smul_eq_mul]
  have size : A.card ≤ B.card + (42*L+11)*(D/6) := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe]
    omega
  let f (r : ↥B) := within univ y 84 r.val
  have sep (r p : ↥B) (hn : r ≠ p) : Disjoint (f r) (f p) :=
    cap.disjoint r.val p.val (fun he => hn (Subtype.ext he))
  have small (r : ↥B) (t : ℕ) : (∑ i ∈ S.present (f r) t, S.height i) ≤ 84 := by
    rw [show f r = within univ y 84 r.val by rfl, Grid.Capacity.present]
    exact cap.inner t r.val
  have all (r : ↥B) (j : ℕ) (hj : j < 42*L+11) :
      (∑ i ∈ S.present (f r) (time j), S.height i) = 84 := by
    rw [show f r = within univ y 84 r.val by rfl, Grid.Capacity.present]
    by_contra ne
    exact (mem_sdiff.mp r.property).2 (mem_biUnion.mpr
      ⟨j,mem_range.mpr hj,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
  obtain ⟨_,M,inj,hM⟩ := reads hq hL hw hm f sep small all
  rw [Fintype.card_coe] at hM
  exact ⟨M,inj,by omega⟩

theorem matching_bound (hq : q ≤ m) (hL : m ≤ 2^L) (hw : Lists v W) (hm : 0 < m)
    (pos : 2 ≤ L) {y : (calendar v W L hm).Job → ℕ}
    (cap : Grid.Capacity (tests v W L hm) y A m D 84) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ q ≤ M.card + (m-A.card) + 8*L*D := by
  obtain ⟨M,inj,hM⟩ := matching hq hL hw hm cap
  refine ⟨M,inj,hM.trans (Nat.add_le_add_left ?_ _)⟩
  have lt : 42*L+11 ≤ 8*L*6 := by omega
  exact (Nat.mul_le_mul_right (D/6) lt).trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega))

end DSA.Hardness.GridFour
