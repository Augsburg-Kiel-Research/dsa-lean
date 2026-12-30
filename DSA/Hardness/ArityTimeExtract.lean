/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeRead
public import DSA.Hardness.ArityTimeRound

@[expose] public section

/-!
# Consecutive phases in a packed extension
-/

namespace DSA.Hardness.Arity
open Finset
open Head.Timed (atTime)

variable {ι J : Type} {H r a K D : ℕ} {B : Grid.Band ι H}
  {W X Y Z : Finset ℕ}

theorem Phase.final_busy (Q : Phase B r a D W X) :
    busy Q.row a (5*(iters r+1)) = cells (Q.output true ∪ Q.output false) (21*a) := by
  ext z
  rw [mem_busy,mem_cells]
  constructor
  · rintro ⟨p,hp,x,hx,l,u⟩
    let i : End r := ⟨p,(survives_iff p).mpr (Head.Timed.mem_atTime.mp hp)⟩
    refine ⟨x,Q.mem_outputs.mpr ⟨i,hx⟩,l,?_⟩
    rw [← end_size i]
    exact u
  · rintro ⟨x,hx,l,u⟩
    obtain ⟨p,hp⟩ := Q.mem_outputs.mp hx
    refine ⟨p.val,Head.Timed.mem_atTime.mpr ((survives_iff p.val).mp p.property),x,hp,l,?_⟩
    rw [end_size p]
    exact u

theorem color_false (p : Piece r) : color false p = !(color true p) := by
  rcases p with ⟨⟩|j|⟨j,k⟩
  · rfl
  · rfl
  · cases k <;> rfl

variable [Fintype J] (P : Prefix J) (ha : 0 < a) (y : Next P r → ℕ)

theorem final_labels (Q : Phase B r a D W X) (V : Phase B r a D Y Z)
    (hQ : Q.row = rows P y true) (hV : V.row = rows P y false) (c : Bool) :
    (extend P r ha).side y c = Q.output c ∪ V.output (!c) := by
  ext z
  rw [Prefix.mem_side,mem_union,Q.mem_output,V.mem_output,hQ,hV]
  constructor
  · rintro ⟨i,e,h⟩
    obtain ⟨⟨j,p⟩,rfl⟩ := (lastEquiv P r ha).symm.surjective i
    change color (P.red j.val) p.val = c at e
    cases hj : P.red j.val
    · rw [hj,color_false] at e
      exact .inr ⟨p,by rw [← e,Bool.not_not],(mem_rows P y).mpr ⟨j,hj,h⟩⟩
    · rw [hj] at e
      exact .inl ⟨p,e,(mem_rows P y).mpr ⟨j,hj,h⟩⟩
  · rintro (⟨p,e,h⟩ | ⟨p,e,h⟩)
    · obtain ⟨j,hj,hz⟩ := (mem_rows P y).mp h
      refine ⟨child P ha j p,?_,hz⟩
      change color (P.red j.val) p.val = c
      rw [hj,e]
    · obtain ⟨j,hj,hz⟩ := (mem_rows P y).mp h
      refine ⟨child P ha j p,?_,hz⟩
      change color (P.red j.val) p.val = c
      rw [hj,color_false,e,Bool.not_not]

theorem fixed_after (Q : Phase B r a D W X) (hQ : Q.row = rows P y true)
    (t : ℕ) (ht : t ≤ span r) :
    crew P ha y true (base P r false + t) = cells (Q.output true ∪ Q.output false) (21*a) := by
  have e : base P r false = base P r true + span r := by simp [base]
  rw [e,crew_after P ha y true (Nat.le_add_right _ _)
    (by have : base P r true = P.T := by simp [base]
        omega)]
  rw [show base P r true + span r = base P r true + 1 + 5*(iters r+1) by
    unfold span; omega, crew_during P ha y true le_rfl,← hQ,Q.final_busy]

variable [Fintype ι] {ha y}

theorem read_round (hr : 7 ≤ r ∧ r%2=1)
    (hp : (extend P r ha).Packed y H) (hs : B.Safe (extend P r ha) y)
    (hu : P.Uniform (21*(r*a)))
    (load : ∀ t : ℕ, t ≤ P.T+2*span r → (extend P r ha).input.load t = K)
    (total : H = B.walls.card + K + D)
    (balance : (starts P y false).card + Fintype.card ι ≤ (starts P y true).card) :
    ∃ u : Round B r a D, u.red = starts P y true ∧ u.blue = starts P y false ∧
      ∀ c, u.finals c = (extend P r ha).side y c := by
  have fixed (t : ℕ) (ht : t ≤ span r) :
      crew P ha y (!true) (base P r true + t) = cells (starts P y false) (21*(r*a)) := by
    exact crew_before P ha y hu false (by simp [base]) (by simpa [base])
  obtain ⟨Q,hQ⟩ := read_phase P hp hs fixed hu load total
  have fixed' (t : ℕ) (ht : t ≤ span r) :
      crew P ha y (!false) (base P r false + t) =
        cells (Q.output true ∪ Q.output false) (21*a) := fixed_after P ha y Q hQ t ht
  obtain ⟨V,hV⟩ := read_phase P hp hs fixed' hu load total
  have pos : 0 < 21*(r*a) := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) ha)
  exact ⟨⟨_,_,balance,(P.line pos hu (restrict_packed P hp)).colors,Q,_,V,rfl⟩,
    rfl,rfl,fun c => (final_labels P ha y Q V hQ hV c).symm⟩

end DSA.Hardness.Arity
