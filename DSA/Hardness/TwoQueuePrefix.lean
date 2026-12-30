/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.PrefixBuild
public import DSA.Hardness.Splice
public import DSA.Hardness.Loss
public import DSA.Queue

@[expose] public section

/-!
## Counting queues of the separating prefix

At the head there are two initial height classes and at most eight
new arrival and height pairs per merge. Each extension contributes at
most seven more pairs for each color. Splicing changes only departures
of old requests, so these labels continue to work after splicing.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J I A : Type} [Fintype J] (P : Prefix J)

/-- The labels actually used in the prefix. -/
def arrivals : Finset (ℕ × ℕ) := univ.image fun i => (P.start i, P.height i)

abbrev Arrival := ↥P.arrivals

def arrivalTag (j : J) : P.Arrival :=
  ⟨(P.start j, P.height j), mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩

theorem arrivalTag_eq {i j : J} (e : P.arrivalTag i = P.arrivalTag j) :
    P.start i = P.start j ∧ P.height i = P.height j :=
  Prod.mk.inj (congrArg Subtype.val e)

theorem arrival_queues : Queue.Compatible P.input P.arrivalTag := by
  intro i j e
  obtain ⟨s,h⟩ := P.arrivalTag_eq e
  simp [input, s, h]

private theorem kinds : Fintype.card Spacing.Division.Kind = 8 := by
  have count := Head.Timed.count 1
  simp only [Head.Timed.Id, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_fin] at count
  omega

private theorem pieces : Fintype.card Piece = 7 := by
  unfold Piece
  rw [Fintype.card_subtype]
  have remove : univ.filter (fun k : Spacing.Division.Kind => k ≠ .parent) =
      univ.erase .parent := by ext; simp
  rw [remove, card_erase_of_mem (mem_univ _), card_univ, kinds]

variable {a : ℕ}

theorem head_arrivals (h : ℕ) (ha : 0 < a) :
    Fintype.card (head h ha).Arrival ≤ 2+8*h := by
  let S := head h ha
  let batch (p : Fin h × Spacing.Division.Kind) :=
    (S.start (Head.Timed.job p.1 p.2), S.height (Head.Timed.job p.1 p.2))
  have sub : S.arrivals ⊆ insert (0,7*a) (insert (0,14*a) (univ.image batch)) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rcases j with ⟨⟩ | i | ⟨i,k⟩
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem
        (mem_image.mpr ⟨(i,k),mem_univ _,rfl⟩))
  have size : (univ.image batch).card ≤ h*8 := by
    apply card_image_le.trans
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, kinds]
  change Fintype.card ↥S.arrivals ≤ _
  rw [Fintype.card_coe]
  have first := card_insert_le (0,14*a) (univ.image batch)
  have last := card_insert_le (0,7*a) (insert (0,14*a) (univ.image batch))
  have := card_le_card sub
  omega

theorem extend_arrivals (ha : 0 < a) :
    Fintype.card (P.extend ha).Arrival ≤ Fintype.card P.Arrival + 14 := by
  let batch (p : Bool × Piece) :=
    (P.T + (if p.1 then 0 else 4) + arrival p.2, Spacing.Division.size p.2.val * a)
  have sub : (P.extend ha).arrivals ⊆ P.arrivals ∪ univ.image batch := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rcases j with j | ⟨j,k⟩
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(P.red j.val,k),mem_univ _,rfl⟩)
  have size : (univ.image batch).card ≤ 14 :=
    card_image_le.trans (by rw [card_univ, Fintype.card_prod, Fintype.card_bool, pieces])
  unfold Arrival
  rw [Fintype.card_coe, Fintype.card_coe]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left size _))

theorem build_arrivals (h d : ℕ) (ha : 0 < a) :
    Fintype.card (build h d a ha).P.Arrival ≤ 2+8*h+14*d := by
  induction d generalizing a with
  | zero => exact head_arrivals h ha
  | succ d ih =>
    have pos : 0 < 3*a := by omega
    let B := build h d (3*a) pos
    apply (B.P.extend_arrivals ha).trans
    have prev : Fintype.card B.P.Arrival ≤ 2+8*h+14*d := ih pos
    omega

/-- Prefix and suffix use disjoint label sets. -/
def spliceTag (tag : I → A) : J ⊕ I → P.Arrival ⊕ A :=
  Sum.map P.arrivalTag tag

theorem splice_queues (S : Prefix I) {tag : I → A}
    (compatible : Queue.Compatible S.input tag) :
    Queue.Compatible (P.splice S).input (P.spliceTag tag) := by
  rintro (i | i) (j | j) e
  · obtain ⟨s,h⟩ := P.arrivalTag_eq (Sum.inl.inj e)
    simp [input, splice, s, h]
  · cases e
  · cases e
  · have c := compatible i j (Sum.inr.inj e)
    simpa [input, splice] using c

/-- Including the eight test classes, the bound is linear in the bit
length. Here the number of initial merges is (3^z-1)/2. -/
theorem queue_count {m ℓ L z : ℕ} (hm : 2 ≤ m) (ht : 2*m-1 = 3^ℓ)
    (hL : L = Nat.clog 2 m) (hz : z = max 1 (Nat.clog 3 L)) (ha : 0 < a) :
    Fintype.card ((build ((3^z-1)/2) (ℓ-z) a ha).P.Arrival ⊕ Fin 8) ≤ 26*L := by
  obtain ⟨_,hl,hz'⟩ := level_bounds hm ht hL hz
  have one : 1 ≤ z := hz.symm ▸ le_max_left _ _
  have := build_arrivals ((3^z-1)/2) (ℓ-z) ha
  rw [Fintype.card_sum, Fintype.card_fin]
  omega

end DSA.Hardness.Prefix
