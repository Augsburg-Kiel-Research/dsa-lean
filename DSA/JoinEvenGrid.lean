/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinFillers
public import DSA.JoinBoxLow

@[expose] public section

/-!
# An even grid for one-slot pairs forces large excess

Floor every unit bottom and index each occupied row by the quotient
modulo two. Each filler uses a whole row since its bottom is even.
Vacancies on all other rows are bounded by the placement excess
plus three, including parity and rounding.
-/

namespace DSA.Join.Phases.Schedule
open Finset
open scoped Classical

variable {α : Type} [Fintype α] {m R : ℕ} (T : Schedule α m R)

def EvenPlacement (C : ℝ) :=
  ∃ y, T.joined.Fits y C ∧ ∀ p : T.Pair, ∃ k : ℕ, y (.inr (.inl p)) = 2*k

structure Grid (z : T.Padded → ℕ) (H : ℕ) : Prop extends Rows.Layout T.joined T.height z H where
  aligned : ∀ p, z (.inr (.inl p)) % 2 = 0

def row (z : T.Padded → ℕ) (i : α) := z (.inl i)/2
def fillerRow (z : T.Padded → ℕ) (p : T.Pair) := z (.inr (.inl p))/2

variable {T} {z : T.Padded → ℕ} {H : ℕ} {C : ℝ}

theorem EvenPlacement.floor (h : T.EvenPlacement C) : ∃ z, T.Grid z ⌊C⌋₊ := by
  obtain ⟨y,hf,he⟩ := h
  have hd : T.joined.Integral T.height := fun _ => rfl
  refine ⟨_,Rows.floor_layout hd hf,fun p => ?_⟩
  obtain ⟨k,hk⟩ := he p
  rw [hk,show (2:ℝ)*k = ((2*k:ℕ):ℝ) by simp,Nat.floor_natCast]
  omega

theorem Grid.cap (h : T.Grid z H) (r s : ℕ) :
    (T.members (T.row z) r s).card ≤ 2 := by
  let f (i : α) := z (.inl i) % 2
  have hi : Set.InjOn f (T.members (T.row z) r s : Set α) := by
    intro i hi j hj he
    obtain ⟨ha,hb⟩ := T.mem_members.mp hi
    obtain ⟨hc,hd⟩ := T.mem_members.mp hj
    by_contra hn
    have hm := T.joined.meet_of_active ((T.unit_active i s).mpr ha) ((T.unit_active j s).mpr hc)
    have hu := h.sep _ _ (by simpa using hn) hm
    simp only [height,row,Sum.elim_inl,f] at hu hb hd he
    omega
  have hm := card_le_card_of_injOn f (t := range 2)
    (fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide))) hi
  rwa [card_range] at hm

theorem Grid.row_count (h : T.Grid z H) (s : Fin (R*m+1)) :
    ((T.live s).image (T.row z)).card + T.fill s ≤ H/2+1 := by
  let A := univ.filter (fun p : T.Pair => p.1.val = s.val)
  have active (p : T.Pair) (hp : p ∈ A) := (T.pair_active p s).mpr (mem_filter.mp hp).2
  have hi : Set.InjOn (T.fillerRow z) (A : Set T.Pair) := by
    intro p hp q hq he
    by_contra hn
    have hu := h.sep _ _ (by simpa using hn)
      (T.joined.meet_of_active (active p hp) (active q hq))
    simp only [height,fillerRow,Sum.elim_inr,Sum.elim_inl] at hu he
    omega
  have hd : Disjoint ((T.live s).image (T.row z)) (A.image (T.fillerRow z)) := by
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨p,hp,he⟩ := mem_image.mp hr'
    have hm := T.joined.meet_of_active ((T.unit_active i s).mpr hi) (active p hp)
    have hu := h.sep _ _ (by simp) hm
    have hh := h.aligned p
    simp only [height,row,fillerRow,Sum.elim_inr,Sum.elim_inl] at hu he
    omega
  have hs : (T.live s).image (T.row z) ∪ A.image (T.fillerRow z) ⊆ range (H/2+1) := by
    intro r hr
    rw [mem_range]
    rcases mem_union.mp hr with hr|hr
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      have := h.top (.inl i)
      unfold row
      omega
    · obtain ⟨p,_,rfl⟩ := mem_image.mp hr
      have := h.top (.inr (.inl p))
      unfold fillerRow
      omega
  have hh := card_le_card hs
  rwa [card_range,card_union_of_disjoint hd,card_image_of_injOn hi,
    show A.card = T.fill s from T.filler_count s] at hh

theorem Grid.packing (h : T.Grid z H) : T.Packing (T.row z) 2 (H+3-T.peak) := by
  refine ⟨h.cap,fun s => ?_⟩
  by_cases hs : s < R*m+1
  · have hh := h.row_count ⟨s,hs⟩
    change ((T.live s).image (T.row z)).card + T.fill s ≤ _ at hh
    rw [show (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat from
      Subsingleton.elim _ _]
    unfold fill at hh
    omega
  · have he : T.live s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have hh := ((T.mem_live.mp hi).2).trans_le ((T.stop_le i).trans
        (Nat.mul_le_mul_right m (T.bound i)))
      omega
    simp [he]

end DSA.Join.Phases.Schedule

namespace DSA.Join.Phases.Blocks
theorem even_grid_lower {h : ℕ} {C : ℝ} (hc : (table h).EvenPlacement C) :
    (table h).peak * (2*(table h).peak).log2 ≤
      6 * (96 * (⌊C⌋₊+3-(table h).peak))^2 := by
  obtain ⟨z,hz⟩ := hc.floor
  exact boxed (by decide : 2 ≤ 2) hz.packing
end DSA.Join.Phases.Blocks
