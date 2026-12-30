/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationCount

@[expose] public section

/-!
# Protect positions at small directed distance

One of the first r distance layers has the required width bound.
All remaining cuts miss the interiors of the positions left for
the recursive calls. The bound for shallow pieces uses their left
endpoints, whose half-open depth is the depth in the piece.
-/
namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

variable {F S A : Finset Seg} {i j r : ℕ} {I J : Seg} {L U b : ℚ} {q : ℕ}

theorem shallow_count (h : Valid F L U q) (hs : S ⊆ F) (hr : F ⊆ ball F S r)
    (hq : 1 ≤ q) (T : Finset Seg) (j : ℕ)
    (ht : ∀ I ∈ T, I.1 < I.2 ∧ I.1 ∈ endpoints F ∧ 0 < depth F I.1 ∧ depth F I.1 ≤ j)
    (hi : Set.InjOn Prod.fst (T : Set Seg)) :
    T.card ≤ 1 + 2*S.card*(4*q*(2*r+1))^(j+1) := by
  obtain ⟨D,hd,hc,he⟩ := rounds h hs hr hq (j+1)
  have hu : T.image Prod.fst ⊆ endpoints D := by
    intro x hx
    obtain ⟨K,hk,rfl⟩ := mem_image.mp hx
    exact he.ends (ht K hk).2.1 (ht K hk).2.2.2 hd h
  rw [← card_image_of_injOn hi]
  apply (card_le_card hu).trans
  apply (endpoints_size D).trans
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 hc).trans (Nat.le_add_left _ _)

theorem cheap (h : Valid F L U q) (hl : L ≤ U) (hs : S ⊆ F)
    (hq : 1 ≤ q) (_hb : 0 < b) (hr : (q:ℚ) ≤ b*r) :
    ∃ i < r, ∑ I ∈ ball F S (i+1) \ ball F S i, width I ≤ b*(U-L) := by
  by_contra! hbad
  have ht (i : ℕ) (hi : i ≤ r) :
      (i:ℚ)*(b*(U-L)) ≤ ∑ I ∈ ball F S i, width I := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact sum_nonneg fun I hI => sub_nonneg.mpr (h.1 I (ball_sub hs _ hI)).2.1.le
    | succ k ih =>
      have he := sum_sdiff (ball_mono (F := F) (S := S) (Nat.le_succ k)) (f := width)
      rw [← he,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact add_le_add (hbad k hi).le (ih (by omega))
  have hr' : r ≠ 0 := by
    intro he
    rw [he,Nat.cast_zero,mul_zero] at hr
    exact (not_lt.mpr hr) (Nat.cast_pos.mpr hq)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr'
  have hu := add_lt_add_of_lt_of_le (hbad i (Nat.lt_succ_self _)) (ht i (Nat.le_succ i))
  rw [sum_sdiff (ball_mono (Nat.le_succ i))] at hu
  have hw := (h.subset (ball_sub hs (i+1))).sum_width hl
  have hp := hw.trans (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hl))
  push_cast at hp
  linarith

theorem Valid.protect (h : Valid F L U q) (hl : L ≤ U) (hs : S ⊆ F)
    (hq : 1 ≤ q) (hb : 0 < b) (hr : (q:ℚ) ≤ b*r) :
    ∃ A B, Protected F S A B L U q r b := by
  obtain ⟨i,hi,hc⟩ := cheap h hl hs hq hb hr
  let A := ball F S i
  let B := ball F S (i+1) \ A
  have ha : A ⊆ F := ball_sub hs i
  have hv := h.subset ha
  have hh : A ⊆ ball A S r :=
    (internal (F := F) (S := S) (i := i) (Subset.refl A)).trans (ball_mono hi.le)
  have hh' : S ⊆ A := ball_start _ _ _
  obtain ⟨D,hd,hk,he⟩ := rounds hv hh' hh hq q
  refine ⟨A,B,ha,sdiff_subset.trans (ball_sub hs _),disjoint_left.mpr
    (fun _ hx hy => (mem_sdiff.mp hy).2 hx),hh',hc,?_,
    (card_le_card (he.full hv hd)).trans hk,fun T j _ => shallow_count hv hh' hh hq T j⟩
  intro I hI J hJ e
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hJ
  exact hn (mem_union_right A (mem_sdiff.mpr ⟨grow hI hj e,fun h' => hn (mem_union_left B h')⟩))

end
end DSA.Project
