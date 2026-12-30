/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridCapacity

@[expose] public section

/-!
## Accounting for rooms in the presence of stationary walls

Reserve all wall cells, all blue intervals and all selected red
intervals. A request outside the rooms can use only the remaining
cells. Unselected red intervals are charged at their full width.
-/

namespace DSA.Hardness.Grid.Capacity
open Finset Prefix Spacing

variable {I : Type} [Fintype I] {S : Prefix I} {H w D m : ℕ} {y : I → ℕ}

private theorem slot_le (hp : S.Packed y H) {t : ℕ} {E : Finset I}
    (live : E ⊆ S.input.live t) (V : Finset ℕ)
    (sub : ∀ i ∈ E, Ico (y i) (y i + S.height i) ⊆ V) :
    (∑ i ∈ E, S.height i) ≤ V.card := by
  let f (i : I) := Ico (y i) (y i + S.height i)
  have ds : (↑E : Set I).PairwiseDisjoint f := by
    intro i hi j hj ne
    have ai := (S.active_iff i t).mp (S.input.mem_live.mp (live hi))
    have aj := (S.active_iff j t).mp (S.input.mem_live.mp (live hj))
    refine disjoint_left.mpr ?_
    intro z hz h'
    have := mem_Ico.mp hz
    have := mem_Ico.mp h'
    have := hp.apart ai aj ne
    omega
  have bound : (E.biUnion f).card ≤ V.card := card_le_card (biUnion_subset.mpr sub)
  rw [card_biUnion ds] at bound
  simpa only [f, Nat.card_Ico, Nat.add_sub_cancel_left] using bound

private def reserved (s : Line H w) (A : Finset ℕ) :=
  (A ∪ s.blue).biUnion (fun x => Ico x (x+w))

private theorem reserved_card (s : Line H w) {A : Finset ℕ} (sub : A ⊆ s.red) :
    (reserved s A).card = (A.card + s.blue.card)*w := by
  have part : A ∪ s.blue ⊆ s.all := union_subset_union sub (Subset.refl _)
  have ds : (↑(A ∪ s.blue) : Set ℕ).PairwiseDisjoint (fun x => Ico x (x+w)) := by
    intro x hx z hz ne
    refine disjoint_left.mpr ?_
    intro u hu h'
    have := mem_Ico.mp hu
    have := mem_Ico.mp h'
    have := s.apart x (part hx) z (part hz) ne
    unfold Separate at this
    omega
  unfold reserved
  rw [card_biUnion ds]
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left, sum_const, smul_eq_mul,
    card_union_of_disjoint (Disjoint.mono_left sub s.colors)]

theorem of_line (s : Line H w) (walls A : Finset ℕ) (red : s.red.card = m)
    (sub : A ⊆ s.red) (wallSub : walls ⊆ range H)
    (total : H = walls.card + s.all.card*w + D)
    (free : ∀ x ∈ s.all, ∀ z ∈ Ico x (x+w), z ∉ walls)
    (hp : S.Packed y H) (safe : ∀ i, ∀ z ∈ Ico (y i) (y i+S.height i), z ∉ walls)
    (clear : ∀ i, ∀ b ∈ s.blue, Separate (y i) (S.height i) b w)
    (cut : ∀ i, ∀ x ∈ A, Separate (y i) (S.height i) x w ∨
      x ≤ y i ∧ y i+S.height i ≤ x+w) :
    Capacity S y A m D w := by
  have size := (card_le_card sub).trans_eq red
  refine ⟨size,fun x hx z hz =>
    s.apart x (mem_union_left _ (sub hx)) z (mem_union_left _ (sub hz)),?_,?_⟩
  · intro t p
    have le : (Ico p.val (p.val+w)).card = w := by simp
    apply le_of_le_of_eq _ le
    apply slot_le hp (t:=t) (filter_subset _ _)
    intro i hi z hz
    have := (mem_filter.mp hi).2
    have := mem_Ico.mp hz
    have := cut i p.val p.property
    unfold Separate at this
    exact mem_Ico.mpr (by omega)
  · intro t
    let V := range H \ (walls ∪ reserved s A)
    have part : A ∪ s.blue ⊆ s.all := union_subset_union sub (Subset.refl _)
    have ds : Disjoint walls (reserved s A) := by
      refine disjoint_left.mpr ?_
      intro z hz h'
      obtain ⟨x,hx,hz'⟩ := mem_biUnion.mp h'
      exact free x (part hx) z hz' hz
    have bound : reserved s A ⊆ range H := by
      intro z hz
      obtain ⟨x,hx,hz'⟩ := mem_biUnion.mp hz
      exact mem_range.mpr ((mem_Ico.mp hz').2.trans_le (s.top _ (part hx)))
    have eq : V.card = (m-A.card)*w+D := by
      have count : s.all.card = (A.card+s.blue.card)+(m-A.card) := by
        rw [Line.all, card_union_of_disjoint s.colors, red]
        omega
      rw [count, Nat.add_mul] at total
      unfold V
      rw [card_sdiff_of_subset (union_subset wallSub bound),
        card_union_of_disjoint ds, reserved_card s sub, card_range]
      omega
    rw [← eq]
    apply slot_le hp (t:=t) (filter_subset _ _)
    intro i hi z hz
    refine mem_sdiff.mpr ⟨mem_range.mpr ((mem_Ico.mp hz).2.trans_le (hp.top_nat i)),?_⟩
    intro hz'
    obtain ⟨x,hx,hz''⟩ := mem_biUnion.mp ((mem_union.mp hz').resolve_left (safe i z hz))
    have := mem_Ico.mp hz
    have := mem_Ico.mp hz''
    rcases mem_union.mp hx with hx | hx
    · have out : ¬ (x ≤ y i ∧ y i < x+w) := (mem_filter.mp hi).2 ⟨x,hx⟩
      have := cut i x hx
      unfold Separate at this
      omega
    · have := clear i x hx
      unfold Separate at this
      omega

end DSA.Hardness.Grid.Capacity
