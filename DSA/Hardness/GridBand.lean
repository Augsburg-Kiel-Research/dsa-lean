/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridSlice
public import DSA.Hardness.GridMiddleSpec

@[expose] public section

/-!
# Vacancies outside the stationary walls
-/

namespace DSA.Hardness.Grid
open Finset Spacing Spacing.Division

structure Band (ι : Type) (H : ℕ) where
  c : ι → Chamber
  high : ∀ i, (c i).hi ≤ H
  dis : ∀ i j, i ≠ j → (c i).hi ≤ (c j).lo ∨ (c j).hi ≤ (c i).lo
  walls : Finset ℕ
  sub : walls ⊆ range H
  clear : ∀ i, ∀ z ∈ Ico (c i).lo (c i).hi, z ∉ walls

namespace Band
variable {ι J : Type} {H w a K D : ℕ} (B : Band ι H) {P : Prefix J} {y : J → ℕ}

structure Safe (P : Prefix J) (y : J → ℕ) : Prop where
  endpts : ∀ i j, (B.c i).cut (y j) (P.height j)
  free : ∀ j, ∀ z ∈ Ico (y j) (y j+P.height j), z ∉ B.walls

variable {B}

theorem Safe.restrict {ha : 0 < a} {z : P.Next → ℕ}
    (h : B.Safe (P.extend ha) z) : B.Safe P (fun j => z (.inl j)) :=
  ⟨fun i j => h.endpts i (.inl j),fun j => h.free (.inl j)⟩

variable [Fintype J]

theorem Safe.last (h : B.Safe P y) (i : ι) (hw : 0 < w)
    (hu : P.Uniform w) (hp : P.Packed y H) :
    ∀ x ∈ (P.line hw hu hp).all, (B.c i).cut x w := by
  intro x hx
  obtain ⟨j,rfl⟩ := P.mem_sides.mp hx
  rw [← hu j]
  exact h.endpts i _

theorem Safe.clean {ha : 0 < a} {z : P.Next → ℕ} (h : B.Safe (P.extend ha) z)
    (i : ι) (hu : P.Uniform (21*a)) (hp : (P.extend ha).Packed z H) (r : Bool) :
    (B.c i).Clean (P.phaseCells hu hp r) := by
  constructor
  · intro k x hx
    obtain ⟨j,_,rfl⟩ := P.mem_rows.mp hx
    rw [← P.stage_height ha hu j k]
    exact h.endpts i _
  · intro x hx
    obtain ⟨j,_,k,hk,rfl⟩ := P.mem_walls.mp hx
    have e : size k * a = Prefix.barrier r a := by
      cases r
      · simp [live] at hk
        rcases hk with rfl | rfl | rfl <;> rfl
      · simp [live] at hk
        subst k
        rfl
    rw [← e,← P.stage_height ha hu]
    exact h.endpts i _

variable (B)
def holes (P : Prefix J) (y : J → ℕ) (t : ℕ) := range H \ (B.walls ∪ P.occupied y t)
variable {B}

theorem Safe.disjoint (h : B.Safe P y) (t : ℕ) :
    Disjoint B.walls (P.occupied y t) := by
  refine disjoint_left.mpr ?_
  intro z hz h'
  obtain ⟨j,_,l,r⟩ := Prefix.mem_occupied.mp h'
  exact h.free j z (mem_Ico.mpr ⟨l,r⟩) hz

theorem Safe.holes_card (h : B.Safe P y) (hp : P.Packed y H) {t : ℕ}
    (load : P.input.load t = K) (total : H = B.walls.card + K + D) :
    (B.holes P y t).card = D := by
  rw [holes,card_sdiff_of_subset (union_subset B.sub (hp.occupied_subset t)),card_range,
    card_union_of_disjoint (h.disjoint t),hp.occupied_card load]
  omega

variable (B)

theorem covered {ha : 0 < a} {z : P.Next → ℕ} (h : B.Safe (P.extend ha) z)
    (i : ι) (hu : P.Uniform (21*a)) (hp : (P.extend ha).Packed z H) (r : Bool) :
    Covered ((B.c i).phase (P.phaseCells hu hp r) (h.clean i hu hp r))
      (fun j => (B.c i).between (B.holes (P.extend ha) z (P.phaseStart r + j.val))) := by
  apply Chamber.coverage
  intro j x hx
  unfold Chamber.span at hx
  by_cases hm : (B.c i).lo+x ∈ (P.extend ha).occupied z (P.phaseStart r + j.val)
  · exact Or.inl hm
  exact Or.inr (mem_sdiff.mpr ⟨mem_range.mpr (by have := B.high i; omega),
    fun he => (mem_union.mp he).elim (B.clear i _ (mem_Ico.mpr (by omega))) hm⟩)

variable [Fintype ι]

theorem sum_le (X : Finset ℕ) :
    ∑ i, ((B.c i).between X).card ≤ X.card := by
  let f (i : ι) := Ico (B.c i).lo (B.c i).hi ∩ X
  have ds : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint f := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro z hz h'
    have := mem_Ico.mp (mem_inter.mp hz).1
    have := mem_Ico.mp (mem_inter.mp h').1
    have := B.dis i j ne
    omega
  have h : ∑ i, ((B.c i).between X).card ≤ ∑ i, (f i).card :=
    sum_le_sum fun _ _ => card_image_le
  rw [← card_biUnion ds] at h
  exact h.trans (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right))

theorem total_cost (v : Fin 5 → Finset ℕ) (hv : ∀ j, (v j).card = D) :
    ∑ i, cost (fun j => (B.c i).between (v j)) ≤ 5*D := by
  unfold cost
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun j _ => (B.sum_le (v j)).trans_eq (hv j))).trans_eq
    (by simp)

end Band
end DSA.Hardness.Grid
