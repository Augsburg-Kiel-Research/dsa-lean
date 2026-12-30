/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ThreeGapsGeometry

@[expose] public section

/-!
# Coverage between the walls of touching blocks

Each touching pair of good blocks contributes a full 22 units. Split
each internal gap at the final boundary. Its two pieces can contribute
to the preceding and the following pair, respectively. Neither piece
is used twice. This counts all runs without enumerating their ends.
-/

namespace DSA.Hardness.Three
open Finset

variable {I : Type} [Fintype I]

structure Blocks (m D : ℕ) (B : Finset ℕ) (good : Finset I) (x l r δ : I → ℕ) : Prop where
  size : Fintype.card I = m
  top : ∀ i, x i + 32 ≤ 32*m+D
  apart : ∀ i j, i ≠ j → Spacing.Separate (x i) 32 (x j) 32
  left : ∀ i ∈ good, l i ∈ B
  right : ∀ i ∈ good, r i ∈ B
  inside : ∀ i ∈ good, x i ≤ l i ∧ r i+5 ≤ x i+32
  clear : ∀ i ∈ good, ∀ b ∈ B, b = l i ∨ b = r i ∨ Spacing.Separate b 5 (x i) 32
  cut : ∀ i ∈ good, l i+5 ≤ x i+δ i ∧ x i+δ i ≤ r i
  same : ∀ i ∈ good, ∀ j ∈ good, x i+32 = x j → δ i = δ j

namespace Blocks
variable {m D b : ℕ} {B : Finset ℕ} {good : Finset I} {x l r δ : I → ℕ}
    (u : Blocks m D B good x l r δ)

def pairs (good : Finset I) (x : I → ℕ) :=
  (good ×ˢ good).filter (fun ij => x ij.1 + 32 = x ij.2)

omit [Fintype I] in
private theorem pair_info (ij : I × I) (h : ij ∈ pairs good x) :
    ij.1 ∈ good ∧ ij.2 ∈ good ∧ x ij.1+32 = x ij.2 := by
  obtain ⟨hp,he⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,he⟩

include u

theorem injective : Function.Injective x := by
  intro i j eq
  by_contra ne
  rcases u.apart i j ne with h|h <;> omega

private theorem first : Set.InjOn (fun ij : I × I => ij.1) ↑(pairs good x) := by
  intro a ha b hb eq
  have ea := (pair_info a ha).2.2
  have eb := (pair_info b hb).2.2
  exact Prod.ext eq (u.injective (ea.symm.trans ((congrArg (fun i => x i+32) eq).trans eb)))

private theorem second : Set.InjOn (fun ij : I × I => ij.2) ↑(pairs good x) := by
  intro a ha b hb eq
  have ea := (pair_info a ha).2.2
  have eb := (pair_info b hb).2.2
  have ex : x a.2 = x b.2 := congrArg x eq
  exact Prod.ext (u.injective (by omega)) eq

/-- All 31 interior integer boundaries of every block and the two
endpoints of each good block lie among the 32m+D+1 strip boundaries.
Only consecutive good blocks can share a counted endpoint. -/
theorem count (bad : m-good.card ≤ b) :
    m-(b+(b+D+1)) ≤ (pairs good x).card := by
  classical
  let inside (i : I) := Ico (x i+1) (x i+32)
  let P := univ.biUnion inside
  let L := good.image x
  let R := good.image (fun i => x i+32)
  have pd : (↑(univ : Finset I) : Set I).PairwiseDisjoint inside := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    have := mem_Ico.mp hz
    have := mem_Ico.mp hz'
    rcases u.apart i j ne with h|h <;> omega
  have open_card : P.card = 31*m := by
    unfold P
    rw [card_biUnion pd, sum_const_nat (m := 31) (fun i _ => by
      unfold inside
      rw [Nat.card_Ico]
      omega),card_univ,u.size,Nat.mul_comm]
  have sub : P ∪ (L ∪ R) ⊆ range (32*m+D+1) := by
    intro z hz
    apply mem_range.mpr
    rcases mem_union.mp hz with he|he
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      have := mem_Ico.mp hi
      have := u.top i
      omega
    · rcases mem_union.mp he with hi|hi
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
        have := u.top i
        omega
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
        have := u.top i
        omega
  have dj : Disjoint P (L ∪ R) := by
    refine disjoint_left.mpr ?_
    intro z hz he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    have lt := mem_Ico.mp hi
    have avoid (j : I) : z ≠ x j ∧ z ≠ x j+32 := by
      by_cases eq : i = j
      · subst j
        omega
      rcases u.apart i j eq with h|h <;> omega
    rcases mem_union.mp he with h|h
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (avoid j).1 rfl
    · obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (avoid j).2 rfl
  have overlap : L ∩ R ⊆ (pairs good x).image (fun ij => x ij.2) := by
    intro z hz
    obtain ⟨left,right⟩ := mem_inter.mp hz
    obtain ⟨i,hi,ei⟩ := mem_image.mp right
    obtain ⟨j,hj,ej⟩ := mem_image.mp left
    exact mem_image.mpr ⟨(i,j),mem_filter.mpr
      ⟨mem_product.mpr ⟨hi,hj⟩,ei.trans ej.symm⟩,ej⟩
  have count := card_le_card sub
  rw [card_union_of_disjoint dj,open_card,card_range] at count
  have both := card_union_add_card_inter L R
  have left : L.card = good.card := card_image_of_injective _ u.injective
  have right : R.card = good.card := card_image_of_injective _
    (fun i j he => u.injective (Nat.add_right_cancel he))
  have := (card_le_card overlap).trans card_image_le
  omega

omit u

/-- The gap at p ends at the next wall, possibly at p itself. -/
def width (B : Finset ℕ) (p : ℕ) : ℕ :=
  let s := B.filter (fun b => p ≤ b)
  if h : s.Nonempty then s.min' h - p else 0

private structure Gap (B : Finset ℕ) (p q : ℕ) : Prop where
  left : ∃ b ∈ B, b+5 = p
  right : q ∈ B
  order : p ≤ q
  clear : ∀ b ∈ B, q ≤ b ∨ b+5 ≤ p
  short : q ≤ p+22

private theorem Gap.endpt {p q : ℕ} (a : Gap B p q) : p + width B p = q := by
  let s := B.filter (fun b => p ≤ b)
  have mem : q ∈ s := mem_filter.mpr ⟨a.right,a.order⟩
  have hn : s.Nonempty := ⟨q,mem⟩
  have le := min'_le s q mem
  have lo := mem_filter.mp (min'_mem s hn)
  have := a.clear (s.min' hn) lo.1
  change p + (if h : s.Nonempty then s.min' h - p else 0) = q
  rw [dite_eq_left hn]
  omega

private theorem narrow_of_gaps {A : Finset ℕ} (h : ∀ p ∈ A, ∃ q, Gap B p q) :
    Narrow B A (width B) := by
  have gap (p) (hp : p ∈ A) : Gap B p (p + width B p) := by
    obtain ⟨q,hq⟩ := h p hp
    rw [hq.endpt]
    exact hq
  exact ⟨fun p hp => (gap p hp).left, fun p hp => (gap p hp).right,
    fun p hp => (gap p hp).clear, fun p hp => Nat.le_of_add_le_add_left (gap p hp).short⟩

include u

private theorem internal (i : I) (hi : i ∈ good) : Gap B (l i+5) (r i) := by
  have := u.inside i hi
  have := u.cut i hi
  refine ⟨⟨l i,u.left i hi,rfl⟩,u.right i hi,by omega,?_,by omega⟩
  intro b hb
  rcases u.clear i hi b hb with h|h|h|h <;> omega

private theorem bridge (ij : I × I) (hij : ij ∈ pairs good x) :
    Gap B (r ij.1+5) (l ij.2) := by
  obtain ⟨hi,hj,he⟩ := pair_info ij hij
  have := u.inside ij.1 hi
  have := u.inside ij.2 hj
  have := u.cut ij.1 hi
  have := u.cut ij.2 hj
  have := u.same ij.1 hi ij.2 hj he
  refine ⟨⟨r ij.1,u.right _ hi,rfl⟩,u.left _ hj,by omega,?_,by omega⟩
  intro b hb
  have hi' := u.clear ij.1 hi b hb
  have hj' := u.clear ij.2 hj b hb
  unfold Spacing.Separate at hi' hj'
  omega

private theorem endpoints {i j : I} (hi : i ∈ good) (hj : j ∈ good)
    {p q : ℕ} (hp : p = l i ∨ p = r i) (hq : q = l j ∨ q = r j)
    (eq : p+5 = q+5) : i = j := by
  have := u.inside i hi
  have := u.inside j hj
  have := u.cut i hi
  have := u.cut j hj
  by_contra ne
  rcases u.apart i j ne with h|h <;> omega

/-- A touching pair contributes its gap across the cut, the piece of
the first internal gap to the right of its boundary, and the piece of
the second internal gap to the left of its boundary. -/
private theorem pieces (ij : I × I) (hij : ij ∈ pairs good x) :
    (r ij.1 - (x ij.1+δ ij.1)) + (x ij.2+δ ij.2 - (l ij.2+5)) +
      width B (r ij.1+5) = 22 := by
  obtain ⟨hi,hj,he⟩ := pair_info ij hij
  have := u.cut ij.1 hi
  have := u.cut ij.2 hj
  have := u.same ij.1 hi ij.2 hj he
  have := (u.bridge ij hij).endpt
  omega

private theorem total :
    22*(pairs good x).card ≤ (∑ i ∈ good, width B (l i+5)) +
      ∑ ij ∈ pairs good x, width B (r ij.1+5) := by
  classical
  let P := pairs good x
  let left (i : I) := x i + δ i - (l i+5)
  let right (i : I) := r i - (x i+δ i)
  have both (i : I) (hi : i ∈ good) : right i + left i = width B (l i+5) := by
    have := (u.internal i hi).endpt
    have := u.cut i hi
    unfold left right
    omega
  have a : (∑ ij ∈ P, right ij.1) ≤ ∑ i ∈ good, right i := by
    have sub : P.image Prod.fst ⊆ good := by
      intro i hi
      obtain ⟨ij,hij,rfl⟩ := mem_image.mp hi
      exact (pair_info ij hij).1
    have h := sum_le_sum_of_subset_of_nonneg (f := right) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_image u.first] at h
    exact h
  have c : (∑ ij ∈ P, left ij.2) ≤ ∑ i ∈ good, left i := by
    have sub : P.image Prod.snd ⊆ good := by
      intro i hi
      obtain ⟨ij,hij,rfl⟩ := mem_image.mp hi
      exact (pair_info ij hij).2.1
    have h := sum_le_sum_of_subset_of_nonneg (f := left) sub (fun _ _ _ => Nat.zero_le _)
    rw [sum_image u.second] at h
    exact h
  have h : (∑ ij ∈ P, (right ij.1 + left ij.2 + width B (r ij.1+5))) = P.card*22 :=
    sum_const_nat (fun ij hij => u.pieces ij hij)
  rw [sum_add_distrib,sum_add_distrib] at h
  rw [Nat.mul_comm,← h, ← sum_congr rfl both,sum_add_distrib]
  exact Nat.add_le_add_right (Nat.add_le_add a c) _

/-- At most b bad blocks and D vacant cells cost at most 2b+D+1
touching pairs. The endpoints of all resulting gaps are actual walls. -/
theorem cover (bad : m-good.card ≤ b) :
    ∃ (A : Finset ℕ) (w : ℕ → ℕ), Narrow B A w ∧
      22*(m-(b+(b+D+1))) ≤ ∑ p ∈ A, w p := by
  let L (i : I) := l i+5
  let R (ij : I × I) := r ij.1+5
  let P := pairs good x
  have il : Set.InjOn L ↑good := by
    intro i hi j hj eq
    exact u.endpoints hi hj (.inl rfl) (.inl rfl) eq
  have ir : Set.InjOn R ↑P := by
    intro i hi j hj eq
    exact u.first hi hj (u.endpoints (pair_info i hi).1 (pair_info j hj).1
      (.inr rfl) (.inr rfl) eq)
  have dj : Disjoint (good.image L) (P.image R) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨i,hi,ei⟩ := mem_image.mp hz
    obtain ⟨ij,hij,ej⟩ := mem_image.mp hz'
    have eq : l i+5 = r ij.1+5 := ei.trans ej.symm
    have same := u.endpoints hi (pair_info ij hij).1 (.inl rfl) (.inr rfl) eq
    rw [← same] at eq
    have := u.cut i hi
    omega
  refine ⟨good.image L ∪ P.image R,width B,narrow_of_gaps ?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hl|hr
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
      exact ⟨_,u.internal i hi⟩
    · obtain ⟨ij,hij,rfl⟩ := mem_image.mp hr
      exact ⟨_,u.bridge ij hij⟩
  · rw [sum_union dj,sum_image il,sum_image ir]
    exact (Nat.mul_le_mul_left 22 (u.count bad)).trans u.total

end Blocks
end DSA.Hardness.Three
