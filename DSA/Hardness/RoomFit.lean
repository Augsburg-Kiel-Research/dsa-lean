/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Blue

@[expose] public section

/-!
## Capacities in the strip after the red requests depart

A job is assigned to a room by its bottom address. The blue jobs at the
boundaries prevent it from crossing into or out of a room. Counting unit
cells bounds the load in a single room and in the remaining space.
-/

namespace DSA.Hardness.Prefix.Gaps
open Finset

variable {H w : ℕ} {B A : Finset ℕ} (g : Gaps H w B A)
variable {I : Type} (s : Finset I) (y v : I → ℕ)

include g in
/-- A bottom in a room implies that the entire job fits there. -/
theorem confined {p x h : ℕ} (hp : p ∈ A) (top : x+h ≤ H)
    (clear : ∀ b ∈ B, x+h ≤ b ∨ b+w ≤ x)
    (inside : p ≤ x ∧ x < p+w) : p ≤ x ∧ x+h ≤ p+w := by
  refine ⟨inside.1, ?_⟩
  rcases g.right p hp with htop | hb
  · exact htop.symm ▸ top
  · have := clear _ hb
    omega

include g in
/-- Even a job starting below a room cannot enter it from below. -/
theorem avoids_room {p x h : ℕ} (hp : p ∈ A)
    (clear : ∀ b ∈ B, x+h ≤ b ∨ b+w ≤ x)
    (outside : ¬ (p ≤ x ∧ x < p+w)) : x+h ≤ p ∨ p+w ≤ x := by
  rcases g.left p hp with hzero | ⟨b,hb,he⟩
  · omega
  · have := clear b hb
    omega

private def occupied : Finset ℕ :=
  s.biUnion (fun i => Ico (y i) (y i + v i))

private theorem occupied_card
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i+v i ≤ y j ∨ y j+v j ≤ y i) :
    (occupied s y v).card = ∑ i ∈ s, v i := by
  have hd : (↑s : Set I).PairwiseDisjoint (fun i => Ico (y i) (y i+v i)) := by
    intro i hi j hj hne
    refine disjoint_left.mpr ?_
    intro z hzi hzj
    have := mem_Ico.mp hzi
    have := mem_Ico.mp hzj
    have := apart i hi j hj hne
    omega
  unfold occupied
  rw [card_biUnion hd]
  simp [Nat.card_Ico]

private theorem occupied_inside (top : ∀ i ∈ s, y i+v i ≤ H) :
    occupied s y v ⊆ range H := by
  intro z hz
  obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
  exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hzi).2 (top i hi))

private theorem occupied_disjoint (C : Finset ℕ)
    (clear : ∀ i ∈ s, ∀ c ∈ C, y i+v i ≤ c ∨ c+w ≤ y i) :
    Disjoint (occupied s y v) (occupied C id (fun _ => w)) := by
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
  obtain ⟨c, hc, hzc⟩ := mem_biUnion.mp hz'
  have := mem_Ico.mp hzi
  have h : c ≤ z ∧ z < c+w := mem_Ico.mp hzc
  have := clear i hi c hc
  omega

include g in
/-- A simultaneous set of jobs assigned to one room has load at most w. -/
theorem room_fit (top : ∀ i ∈ s, y i+v i ≤ H)
    (clear : ∀ i ∈ s, ∀ b ∈ B, y i+v i ≤ b ∨ b+w ≤ y i)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i+v i ≤ y j ∨ y j+v j ≤ y i)
    {p : ℕ} (hp : p ∈ A) (inside : ∀ i ∈ s, p ≤ y i ∧ y i < p+w) :
    ∑ i ∈ s, v i ≤ w := by
  have sub : occupied s y v ⊆ Ico p (p+w) := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
    have := mem_Ico.mp hzi
    have := g.confined hp (top i hi) (clear i hi) (inside i hi)
    exact mem_Ico.mpr (by omega)
  rw [← occupied_card s y v apart]
  exact (card_le_card sub).trans_eq (by simp [Nat.card_Ico])

include g in
/-- Outside jobs, all blue barriers, and all selected rooms occupy
pairwise disjoint sets of cells. No fill assumption on the rooms is used. -/
theorem outside_fit (top : ∀ i ∈ s, y i+v i ≤ H)
    (clear : ∀ i ∈ s, ∀ b ∈ B, y i+v i ≤ b ∨ b+w ≤ y i)
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → y i+v i ≤ y j ∨ y j+v j ≤ y i)
    (blueTop : ∀ b ∈ B, b+w ≤ H)
    (blueApart : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → b+w ≤ c ∨ c+w ≤ b)
    (outside : ∀ i ∈ s, ∀ p : ↥A, ¬ (p.val ≤ y i ∧ y i < p.val+w)) :
    (∑ i ∈ s, v i) + (B.card + A.card)*w ≤ H := by
  let blue := occupied B id (fun _ => w)
  let rooms := occupied A id (fun _ => w)
  have noRoom : ∀ i ∈ s, ∀ p ∈ A, y i+v i ≤ p ∨ p+w ≤ y i :=
    fun i hi p hp => g.avoids_room hp (clear i hi) (outside i hi ⟨p,hp⟩)
  have ds : Disjoint (occupied s y v) (blue ∪ rooms) :=
    disjoint_union_right.mpr ⟨occupied_disjoint s y v B clear, occupied_disjoint s y v A noRoom⟩
  have db : Disjoint blue rooms :=
    (occupied_disjoint A id (fun _ => w) B (fun p hp b hb => (g.clear p hp b hb).symm)).symm
  have sub : occupied s y v ∪ (blue ∪ rooms) ⊆ range H :=
    union_subset (occupied_inside s y v top)
      (union_subset (occupied_inside B id (fun _ => w) blueTop)
        (occupied_inside A id (fun _ => w) g.top))
  have cb : blue.card = B.card*w :=
    (occupied_card B id (fun _ => w) blueApart).trans (sum_const_nat (fun _ _ => rfl))
  have ca : rooms.card = A.card*w :=
    (occupied_card A id (fun _ => w) g.apart).trans (sum_const_nat (fun _ _ => rfl))
  have h := card_le_card sub
  rw [card_union_of_disjoint ds, card_union_of_disjoint db, occupied_card s y v apart,
    cb, ca, ← Nat.add_mul, card_range] at h
  exact h

end DSA.Hardness.Prefix.Gaps
