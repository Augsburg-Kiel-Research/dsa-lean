/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationRound

@[expose] public section

/-!
# Repeated removals and the count of shallow pieces
-/
namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

variable {F S A : Finset Seg} {i j r : ℕ} {I J : Seg} {L U : ℚ} {q : ℕ} {x : ℚ}

theorem round_size {k m n : ℕ} (hm : m ≤ n*(2*r+1)) (hq : 1 ≤ q) :
    m + (m*(2*q))*(4*q*(2*r+1))^k ≤ n*(4*q*(2*r+1))^(k+1) := by
  let c := 4*q*(2*r+1)
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.succ_pos _)
  have ht : m ≤ m*(2*q)*c^k :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*q)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hc))
  apply (Nat.add_le_add_right ht _).trans
  rw [← two_mul,← mul_assoc,← mul_assoc]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm))).trans
  rw [pow_succ]
  apply le_of_eq
  ring


theorem rounds (h : Valid F L U q) (hs : S ⊆ F) (hr : F ⊆ ball F S r)
    (hq : 1 ≤ q) (k : ℕ) :
    ∃ D : Finset Seg, D ⊆ F ∧ D.card ≤ S.card*(4*q*(2*r+1))^k ∧ Counts D F k := by
  induction k generalizing F S with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,fun _ _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨A,ha,hs',hc,hp⟩ := protects_all h hs hr
    have hv := h.subset (sdiff_subset (t := A))
    have hr' : F \ A ⊆ ball (F \ A) (next (F \ A) A) r := by
      intro J hj
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hj
      exact last_exit hs' r (mem_sdiff.mpr ⟨hr hu,hn⟩)
    obtain ⟨B,hb,hm,hh⟩ := ih hv (filter_subset _ _) hr'
    have hd : Disjoint A B := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hb hj)).2 hi
    refine ⟨A ∪ B,union_subset ha (hb.trans sdiff_subset),?_,hp.count.combine hh hd⟩
    rw [card_union_of_disjoint hd]
    exact (Nat.add_le_add le_rfl (hm.trans (Nat.mul_le_mul_right _ (outdegree hv A)))).trans
      (round_size hc hq)

theorem Counts.full (h : Valid F L U q) (ha : A ⊆ F) (hc : Counts A F q) : F ⊆ A := by
  intro I hi
  by_contra hn
  have hp := (h.1 I hi).2.1
  have hl := hc I (mem_sdiff.mpr ⟨hi,hn⟩) I.1 le_rfl hp.le (Or.inl hp)
  have ht : depth A I.1 < depth F I.1 := by
    refine card_lt_card ⟨filter_subset_filter _ ha,?_⟩
    intro hg
    exact hn (mem_filter.mp (hg (mem_filter.mpr ⟨hi,le_rfl,hp⟩))).1
  exact (h.2 _).not_gt (hl.trans_lt ht)

theorem Counts.ends (h : Counts A F (j+1)) (hx : x ∈ endpoints F) (hl : depth F x ≤ j)
    (ha : A ⊆ F) (hv : Valid F L U q) : x ∈ endpoints A := by
  by_contra hn
  have hh (I : Seg) (hi : I ∈ F) (he : x = I.1 ∨ x = I.2) : False := by
    have hn' : I ∉ A := by
      intro hm
      exact hn (he.elim (fun e => e.symm ▸ left_endpoint hm)
        (fun e => e.symm ▸ right_endpoint hm))
    have hp := (hv.1 I hi).2.1.le
    have hc := h I (mem_sdiff.mpr ⟨hi,hn'⟩) x (he.elim Eq.ge (fun e => hp.trans_eq e.symm))
      (he.elim (fun e => e.trans_le hp) Eq.le) (Or.inr hn)
    exact (Nat.not_succ_le_self j) (hc.trans ((card_le_card (filter_subset_filter _ ha)).trans hl))
  rcases mem_union.mp hx with he|he
  · obtain ⟨I,hi,he⟩ := mem_image.mp he
    exact hh _ hi (.inl he.symm)
  · obtain ⟨I,hi,he⟩ := mem_image.mp he
    exact hh _ hi (.inr he.symm)

end
end DSA.Project
