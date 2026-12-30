/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimePhase

@[expose] public section

/-!
# Reading color classes from actual lifetimes

Every active job belongs to the color of its original parent. Before
that color's phase these jobs are the parents, and afterwards exactly
the final children. During the phase their addresses give the rows
of the head timetable.
-/

namespace DSA.Hardness.Arity
open Finset
open Head.Timed (atTime)

variable {ι J : Type} {H r a K D : ℕ} {B : Grid.Band ι H}
  (P : Prefix J) {ha : 0 < a} {y : Next P r → ℕ}

theorem restrict_packed (hp : (extend P r ha).Packed y H) :
    P.Packed (fun j => y (.inl j)) H := by
  refine ⟨hp.nonneg, fun i => hp.bottom (.inl i), fun i => hp.top (.inl i), ?_⟩
  intro i j hne meet
  have meet' : (extend P r ha).input.Meet (.inl i) (.inl j) := by
    change (P.start i : ℚ) < oldStop P r j ∧ (P.start j : ℚ) < oldStop P r i
    exact ⟨meet.1.trans_le (Nat.cast_le.mpr (old_times P r j).1),
      meet.2.trans_le (Nat.cast_le.mpr (old_times P r i).1)⟩
  exact hp.sep (.inl i) (.inl j) (fun h => hne (Sum.inl.inj h)) meet'

theorem restrict_safe (hs : B.Safe (extend P r ha) y) :
    B.Safe P (fun j => y (.inl j)) :=
  ⟨fun i j => hs.endpts i (.inl j), fun j => hs.free (.inl j)⟩

def owner : Next P r → Bool := Sum.elim P.red (fun v => P.red v.1.val)

variable [Fintype J] (ha : 0 < a) (y : Next P r → ℕ)

def crew (c : Bool) (t : ℕ) :=
  (((extend P r ha).input.live t).filter fun j => owner P j = c).biUnion fun j =>
    Ico (y j) (y j + (extend P r ha).height j)

theorem mem_crew {c : Bool} {z t : ℕ} :
    z ∈ crew P ha y c t ↔ ∃ j, (extend P r ha).Active j t ∧ owner P j = c ∧
      y j ≤ z ∧ z < y j + (extend P r ha).height j := by
  simp only [crew, mem_biUnion, mem_filter, Instance.mem_live, Prefix.active_iff, mem_Ico,
    and_assoc]

theorem occupied_crew (c : Bool) (t : ℕ) :
    (extend P r ha).occupied y t = crew P ha y (!c) t ∪ crew P ha y c t := by
  ext z
  rw [Prefix.mem_occupied,mem_union,mem_crew,mem_crew]
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases e : owner P j = c
    · exact .inr ⟨j,hj,e,h⟩
    · exact .inl ⟨j,hj,by cases c <;> cases he : owner P j <;> simp_all,h⟩
  · rintro (⟨j,hj,_,h⟩ | ⟨j,hj,_,h⟩) <;> exact ⟨j,hj,h⟩

def starts (c : Bool) := P.side (fun j => y (.inl j)) c

def rows (c : Bool) (p : Piece r) :=
  (univ.filter (fun j : P.Last => P.red j.val = c)).image (fun j => y (.inr (j,p)))

theorem mem_rows {x : ℕ} {c : Bool} {p : Piece r} :
    x ∈ rows P y c p ↔ ∃ j : P.Last, P.red j.val = c ∧ y (.inr (j,p)) = x := by
  simp [rows]

theorem rows_card (hp : (extend P r ha).Packed y H) (c : Bool) (p : Piece r) :
    (rows P y c p).card ≤ (starts P y c).card := by
  unfold starts Prefix.side
  rw [card_image_of_injective _ (P.last_injective (restrict_packed P hp))]
  exact card_image_le

theorem crew_before (hu : P.Uniform (21*(r*a))) (c : Bool) {t : ℕ}
    (hl : P.T ≤ t) (ht : t ≤ base P r c) :
    crew P ha y c t = cells (starts P y c) (21*(r*a)) := by
  ext z
  rw [mem_crew,mem_cells]
  constructor
  · rintro ⟨j|⟨j,p⟩,hj,e,l,u⟩
    · let i : P.Last := ⟨j,((old_in_round P ha r hl j).mp hj).1⟩
      refine ⟨_,P.mem_side.mpr ⟨i,e,rfl⟩,l,?_⟩
      rw [← hu i]
      exact u
    · change P.red j.val = c at e
      exact (not_started P ha j p (by rw [e]; exact ht) hj).elim
  · rintro ⟨x,hx,l,u⟩
    obtain ⟨j,e,rfl⟩ := P.mem_side.mp hx
    refine ⟨.inl j.val,(parent_active P ha r hl j).mpr (by rw [e]; exact ht),e,l,?_⟩
    rw [← hu j] at u
    exact u

theorem crew_during (c : Bool) {t : ℕ} (ht : t ≤ 5*(iters r+1)) :
    crew P ha y c (base P r c + 1 + t) = busy (rows P y c) a t := by
  have hl := (phase P r c).1
  ext z
  rw [mem_crew,mem_busy]
  constructor
  · rintro ⟨j|⟨j,p⟩,hj,e,l,u⟩
    · change P.red j = c at e
      have h := ((old_in_round P ha r (by omega) j).mp hj).2
      rw [e] at h
      omega
    · change P.red j.val = c at e
      rw [← e] at hj
      exact ⟨p,Head.Timed.mem_atTime.mpr ((active P ha j p ht).mp hj),_,
        (mem_rows P y).mpr ⟨j,e,rfl⟩,l,u⟩
  · rintro ⟨p,hp,x,hx,l,u⟩
    obtain ⟨j,e,rfl⟩ := (mem_rows P y).mp hx
    refine ⟨.inr (j,p),?_,e,l,u⟩
    rw [← e]
    exact (active P ha j p ht).mpr (Head.Timed.mem_atTime.mp hp)

theorem crew_after (c : Bool) {t : ℕ} (hl : base P r c + span r ≤ t)
    (ht : t ≤ P.T+2*span r) :
    crew P ha y c t = crew P ha y c (base P r c + span r) := by
  have hu := (phase P r c).1
  have hd : 0 < span r := by unfold span; omega
  have active_iff (i : Next P r) (hi : owner P i = c) :
      (extend P r ha).Active i t ↔ (extend P r ha).Active i (base P r c + span r) := by
    rcases i with j|⟨j,p⟩
    · change P.red j = c at hi
      rw [old_in_round P ha r (by omega),old_in_round P ha r (by omega),hi]
      omega
    · change P.red j.val = c at hi
      rw [persistent P ha j p (by rw [hi]; exact hl) ht,
        persistent P ha j p (by rw [hi]) (by omega)]
  ext z
  rw [mem_crew,mem_crew]
  constructor
  · rintro ⟨j,hj,e,h⟩
    exact ⟨j,(active_iff j e).mp hj,e,h⟩
  · rintro ⟨j,hj,e,h⟩
    exact ⟨j,(active_iff j e).mpr hj,e,h⟩

end DSA.Hardness.Arity
