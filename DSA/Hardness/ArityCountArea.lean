/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountWindow
public import DSA.Hardness.ArityCountMass

@[expose] public section

/-!
# Occupied cells in a window

A family of simultaneous pieces occupies disjoint cells. Intersecting
the starts with a window recovers exactly the pieces inside the window,
as no piece can cross its boundaries.
-/

namespace DSA.Hardness.Arity.Phase
open Finset
open Head.Timed (atTime)

variable {ι : Type} {H r a D t : ℕ} {B : Grid.Band ι H} {blocked source : Finset ℕ}
    (P : Phase B r a D blocked source) {I : Finset ℕ} {J : Finset (Piece r)}

def multiplicity (I : Finset ℕ) (p : Piece r) := (I ∩ P.row p).card

def occupied (I : Finset ℕ) (J : Finset (Piece r)) :=
  J.biUnion (fun p => cells (I ∩ P.row p) (units p*a))

theorem mem_occupied {z : ℕ} : z ∈ P.occupied I J ↔
    ∃ p ∈ J, ∃ y ∈ I ∩ P.row p, y ≤ z ∧ z < y+units p*a := by
  simp only [occupied,mem_biUnion,mem_cells]

theorem area (I : Finset ℕ) (ht : t ≤ 5*(iters r+1)) (sub : J ⊆ atTime (iters r+1) t) :
    (P.occupied I J).card = loadUnits (P.multiplicity I) J * a := by
  have ds : (↑J : Set (Piece r)).PairwiseDisjoint
      (fun p => cells (I ∩ P.row p) (units p*a)) := by
    intro p hp q hq hn
    refine disjoint_left.mpr ?_
    intro z h h'
    obtain ⟨x,hx,l,u⟩ := mem_cells.mp h
    obtain ⟨y,hy,l',u'⟩ := mem_cells.mp h'
    rcases P.apart t ht p (sub hp) q (sub hq) x (mem_inter.mp hx).2 y
      (mem_inter.mp hy).2 (.inr hn) with e | e <;> omega
  rw [occupied,card_biUnion ds,loadUnits,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have step : (↑(I ∩ P.row p) : Set ℕ).PairwiseDisjoint (fun x => Ico x (x+units p*a)) := by
    intro x hx y hy hn
    refine disjoint_left.mpr ?_
    intro z h h'
    have := mem_Ico.mp h
    have := mem_Ico.mp h'
    rcases P.apart t ht p (sub hp) p (sub hp) x (mem_inter.mp hx).2 y
      (mem_inter.mp hy).2 (.inl hn) with e | e <;> omega
  rw [cells,card_biUnion step]
  simp only [Nat.card_Ico,Nat.add_sub_cancel_left,sum_const,smul_eq_mul,multiplicity]
  ring

variable {P} {lo hi : ℕ → ℕ} {T : Finset ℕ} (h : P.Tight lo hi T) {x : ℕ}
include h

theorem Tight.inside_job (hx : x ∈ T) {p : Piece r} {y : ℕ}
    (hy : y ∈ Ico (lo x) (hi x) ∩ P.row p) : Ico y (y+units p*a) ⊆ Ico (lo x) (hi x) := by
  intro z hz
  have := mem_Ico.mp hz
  have := mem_Ico.mp (mem_inter.mp hy).1
  have := h.cut x hx p y (mem_inter.mp hy).2
  exact mem_Ico.mpr (by omega)

theorem Tight.occupied_sub (hx : x ∈ T) (J : Finset (Piece r)) :
    P.occupied (Ico (lo x) (hi x)) J ⊆ Ico (lo x) (hi x) := by
  intro z hz
  obtain ⟨p,_,y,hy,l,u⟩ := P.mem_occupied.mp hz
  exact h.inside_job hx hy (mem_Ico.mpr ⟨l,u⟩)

theorem Tight.vacant (hx : x ∈ T) (ht : t ≤ 5*(iters r+1)) :
    let I := Ico (lo x) (hi x)
    I ∩ P.holes (1+t) = I \ P.occupied I (atTime (iters r+1) t) := by
  obtain ⟨i,l,u⟩ := h.chamber x hx
  intro I
  ext z
  rw [P.holes_succ t ht, mem_inter,mem_sdiff,mem_sdiff]
  refine and_congr_right (fun hz => ?_)
  have := mem_Ico.mp hz
  have := B.high i
  have wall := B.clear i z (mem_Ico.mpr (by omega))
  have clear := disjoint_left.mp (h.clear x hx) hz
  have busy' : z ∈ busy P.row a t ↔ z ∈ P.occupied I (atTime (iters r+1) t) := by
    rw [mem_busy,P.mem_occupied]
    constructor
    · rintro ⟨p,hp,y,hy,le,lt⟩
      have := h.cut x hx p y hy
      exact ⟨p,hp,y,mem_inter.mpr ⟨mem_Ico.mpr (by omega),hy⟩,le,lt⟩
    · rintro ⟨p,hp,y,hy,le,lt⟩
      exact ⟨p,hp,y,(mem_inter.mp hy).2,le,lt⟩
  simp only [mem_range, mem_union,wall,clear,false_or,busy',true_and,show z < H by omega]

theorem Tight.load (hx : x ∈ T) (ht : t ≤ 5*(iters r+1))
    (slack : (Ico (lo x) (hi x) ∩ P.holes (1+t)).card < a) :
    loadUnits (P.multiplicity (Ico (lo x) (hi x))) (atTime (iters r+1) t) = 21*r := by
  have := h.low x hx
  have := h.high x hx
  refine tight_mass (w := hi x-lo x) (by omega) (by omega) ?_ slack
  rw [h.vacant hx ht,card_sdiff_of_subset (h.occupied_sub hx _),
    ← P.area _ ht (Subset.refl _),Nat.add_sub_of_le (card_le_card (h.occupied_sub hx _)),Nat.card_Ico]

theorem Tight.charge (v : Finset ℕ) {S : Finset ℕ} (sub : S ⊆ T) :
    ∑ x ∈ S, (Ico (lo x) (hi x) ∩ v).card ≤ v.card := by
  have ds : (↑S : Set ℕ).PairwiseDisjoint (fun x => Ico (lo x) (hi x) ∩ v) := by
    intro x hx y hy hn
    refine disjoint_left.mpr ?_
    intro z h₁ h₂
    have := mem_Ico.mp (mem_inter.mp h₁).1
    have := mem_Ico.mp (mem_inter.mp h₂).1
    rcases h.apart x (sub hx) y (sub hy) hn with e | e <;> omega
  exact (card_biUnion ds).symm.le.trans (card_le_card
    (biUnion_subset.mpr fun _ _ => inter_subset_right))

end DSA.Hardness.Arity.Phase
