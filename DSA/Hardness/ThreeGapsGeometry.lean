/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeGaps
public import DSA.Hardness.Checkpoints
public import DSA.Hardness.Occupancy

@[expose] public section

/-!
# Gaps between height-five walls

A gap begins at the top of a wall and ends at the bottom of the next
one. Its width may be zero. The same set of jobs occupies a given gap
throughout the tape in the sense that their bottom addresses determine
membership independently of the checkpoint.
-/

namespace DSA.Hardness.Three
open Finset

/-- B contains the bottoms of all permanent walls. -/
structure Strip {I : Type} (S : Prefix I) (m D : ℕ) (B : Finset ℕ) (y : I → ℕ) : Prop where
  count : B.card = 2*m
  top : ∀ b ∈ B, b+5 ≤ 32*m+D
  apart : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Spacing.Separate b 5 b' 5
  packed : S.Packed y (32*m+D)
  clear : ∀ i, ∀ b ∈ B, Spacing.Separate (y i) (S.height i) b 5

/-- Selected gaps of width at most 22, indexed by bottom address. -/
structure Narrow (B A : Finset ℕ) (w : ℕ → ℕ) : Prop where
  left : ∀ p ∈ A, ∃ b ∈ B, b+5 = p
  right : ∀ p ∈ A, p+w p ∈ B
  clear : ∀ p ∈ A, ∀ b ∈ B, Spacing.Separate p (w p) b 5
  width : ∀ p ∈ A, w p ≤ 22

variable {B A A' : Finset ℕ} {w : ℕ → ℕ}

theorem Narrow.restrict (g : Narrow B A w) (sub : A' ⊆ A) : Narrow B A' w :=
  ⟨fun p hp => g.left p (sub hp),fun p hp => g.right p (sub hp),
   fun p hp => g.clear p (sub hp),fun p hp => g.width p (sub hp)⟩

theorem Narrow.apart (g : Narrow B A w) (p : ℕ) (hp : p ∈ A)
    (q : ℕ) (hq : q ∈ A) (ne : p ≠ q) : p+w p ≤ q ∨ q+w q ≤ p := by
  obtain ⟨b,hb,eb⟩ := g.left p hp
  obtain ⟨c,hc,ec⟩ := g.left q hq
  have x := g.clear p hp c hc
  have z := g.clear q hq b hb
  unfold Spacing.Separate at x z
  omega

variable {I : Type} [Fintype I]

def residents (y : I → ℕ) (w : ℕ → ℕ) (p : ℕ) :=
  univ.filter (fun i => p ≤ y i ∧ y i < p + w p)

theorem Narrow.separate (g : Narrow B A w) (y : I → ℕ) {p q : ℕ}
    (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) :
    Disjoint (residents y w p) (residents y w q) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  have := g.apart p hp q hq ne
  omega

namespace Strip

variable {m D : ℕ} {S : Prefix I} {y : I → ℕ} (u : Strip S m D B y) (g : Narrow B A w)

private def walls (B : Finset ℕ) := B.biUnion (fun b => Ico b (b+5))

private def busy (S : Prefix I) (B : Finset ℕ) (y : I → ℕ) (t : ℕ) :=
  S.occupied y t ∪ walls B

include u in
private theorem inside (t : ℕ) : busy S B y t ⊆ range (32*m+D) := by
  refine union_subset (u.packed.occupied_subset t) ?_
  intro x hx
  obtain ⟨b,hb,e⟩ := mem_biUnion.mp hx
  exact mem_range.mpr ((mem_Ico.mp e).2.trans_le (u.top b hb))

include u in
private theorem size (t : ℕ) (full : (∑ i ∈ S.input.live t, S.height i) = m*22) :
    (busy S B y t).card = 32*m := by
  have dw : (↑B : Set ℕ).PairwiseDisjoint (fun b => Ico b (b+5)) := by
    intro b hb c hc ne
    refine disjoint_left.mpr ?_
    intro x h₁ h₂
    have := mem_Ico.mp h₁
    have := mem_Ico.mp h₂
    rcases u.apart b hb c hc ne with e|e <;> omega
  have dj : Disjoint (S.occupied y t) (walls B) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,_,hi⟩ := Prefix.mem_occupied.mp hx
    obtain ⟨b,hb,e⟩ := mem_biUnion.mp hy
    have := mem_Ico.mp e
    rcases u.clear i b hb with h|h <;> omega
  have job : (S.occupied y t).card = m*22 := by
    apply u.packed.occupied_card
    rw [S.load_nat, full]
  rw [busy,card_union_of_disjoint dj,job,walls,card_biUnion dw]
  simp [Nat.card_Ico,u.count]
  omega

include u g in
/-- Within a selected gap, exactly the cells of its live residents are occupied. -/
private theorem local_load (p : ℕ) (hp : p ∈ A) (t : ℕ) :
    (∑ i ∈ S.present (residents y w p) t, S.height i) =
      (Ico p (p+w p) ∩ busy S B y t).card := by
  let R := S.present (residents y w p) t
  let cells (i : I) := Ico (y i) (y i + S.height i)
  have hd : (↑R : Set I).PairwiseDisjoint cells := by
    intro i hi j hj ne
    refine disjoint_left.mpr ?_
    intro x h₁ h₂
    have := mem_Ico.mp h₁
    have := mem_Ico.mp h₂
    rcases u.packed.apart (S.mem_present.mp hi).1 (S.mem_present.mp hj).1 ne with h|h <;> omega
  have eq : Ico p (p+w p) ∩ busy S B y t = R.biUnion cells := by
    ext x
    constructor
    · intro hx
      obtain ⟨inGap,active⟩ := mem_inter.mp hx
      have := mem_Ico.mp inGap
      rcases mem_union.mp active with hi|hb
      · obtain ⟨i,ai,xi⟩ := Prefix.mem_occupied.mp hi
        obtain ⟨b,hb,eb⟩ := g.left p hp
        have sep := u.clear i b hb
        unfold Spacing.Separate at sep
        have ri : i ∈ residents y w p := mem_filter.mpr ⟨mem_univ _, by omega⟩
        exact mem_biUnion.mpr ⟨i,S.mem_present.mpr ⟨ai,ri⟩,mem_Ico.mpr xi⟩
      · obtain ⟨b,mem,e⟩ := mem_biUnion.mp hb
        have := mem_Ico.mp e
        rcases g.clear p hp b mem with h|h <;> omega
    · intro hx
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
      obtain ⟨ai,ri⟩ := S.mem_present.mp hi
      have := (mem_filter.mp ri).2
      have hx := mem_Ico.mp xi
      have sep := u.clear i _ (g.right p hp)
      unfold Spacing.Separate at sep
      exact mem_inter.mpr ⟨mem_Ico.mpr (by omega),
        mem_union_left _ (Prefix.mem_occupied.mpr ⟨i,ai,hx⟩)⟩
  rw [eq,card_biUnion hd]
  simp [cells,Nat.card_Ico,R]

include u g in
theorem capacity (p : ℕ) (hp : p ∈ A) (t : ℕ) :
    (∑ i ∈ S.present (residents y w p) t, S.height i) ≤ w p := by
  rw [u.local_load g p hp t]
  exact (card_le_card inter_subset_left).trans_eq (by simp [Nat.card_Ico])

include u g in
theorem select {k : ℕ} (time : ℕ → ℕ)
    (full : ∀ j, j < k → (∑ i ∈ S.input.live (time j), S.height i) = m*22) :
    ∃ T : Finset ℕ, T ⊆ A ∧ A.card ≤ T.card + k*D ∧
      ∀ p ∈ T, ∀ j, j < k →
        (∑ i ∈ S.present (residents y w p) (time j), S.height i) = w p := by
  let scan : Spacing.Scan (32*m) D k :=
    { tested := A
      lo := id
      hi := fun p => p+w p
      top := fun p hp => (Nat.le_add_right _ 5).trans (u.top _ (g.right p hp))
      apart := g.apart
      busy := fun j => busy S B y (time j.val)
      inside := fun j => u.inside _
      load := fun j => u.size _ (full _ j.isLt) }
  have loss : (scan.failed 1).card ≤ k*D := by simpa using scan.failure_bound 1
  refine ⟨A \ scan.failed 1,sdiff_subset,?_,?_⟩
  · have sub : scan.failed 1 ⊆ A := filter_subset _ _
    rw [card_sdiff_of_subset sub]
    omega
  · intro p hp j hj
    obtain ⟨ha,ne⟩ := mem_sdiff.mp hp
    have z : (scan.free p ⟨j,hj⟩).card = 0 := by
      by_contra nz
      exact ne (mem_filter.mpr ⟨ha,⟨j,hj⟩,Nat.pos_of_ne_zero nz⟩)
    have he := card_sdiff_add_card_inter (Ico p (p+w p)) (busy S B y (time j))
    change (Ico p (p+w p) \ busy S B y (time j)).card = 0 at z
    rw [z,zero_add,Nat.card_Ico,Nat.add_sub_cancel_left] at he
    exact (u.local_load g p ha _).trans he

end Strip
end DSA.Hardness.Three
