/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeCrew

@[expose] public section

/-!
# Extracting a phase from a packed extension
-/

namespace DSA.Hardness.Arity
open Finset
open Head.Timed (atTime)

variable {ι J : Type} [Fintype J] {H r a K D : ℕ} {B : Grid.Band ι H}
  (P : Prefix J) {ha : 0 < a} {y : Next P r → ℕ} {c : Bool} {blocked : Finset ℕ}
  (hp : (extend P r ha).Packed y H) (hs : B.Safe (extend P r ha) y)
  (fixed : ∀ t, t ≤ span r → crew P ha y (!c) (base P r c + t) = blocked)

include hp hs fixed in
private theorem avoids (j : Next P r) (hj : owner P j = c) {t : ℕ} (ht : t ≤ span r)
    (live : (extend P r ha).Active j (base P r c + t)) :
    ∀ z ∈ Ico (y j) (y j + (extend P r ha).height j), z ∉ B.walls ∪ blocked := by
  intro z hz h
  rcases mem_union.mp h with h | h
  · exact hs.free j z hz h
  rw [← fixed t ht] at h
  obtain ⟨i,hi,e,l,u⟩ := (mem_crew P ha y).mp h
  have ne : i ≠ j := by
    rintro rfl
    simp [hj] at e
  have := mem_Ico.mp hz
  rcases hp.apart hi live ne with h|h <;> omega

include hp hs fixed in
theorem read_phase (hu : P.Uniform (21*(r*a)))
    (load : ∀ t : ℕ, t ≤ P.T+2*span r → (extend P r ha).input.load t = K)
    (total : H = B.walls.card + K + D) :
    ∃ Q : Phase B r a D blocked (starts P y c), Q.row = rows P y c := by
  have h := phase P r c
  have old_live (j : P.Last) (e : P.red j.val = c) :
      (extend P r ha).Active (.inl j.val) (base P r c) :=
    (parent_active P ha r h.1 j).mpr (by rw [e])
  have new_live (j : P.Last) (e : P.red j.val = c) (p : Piece r) {t : ℕ}
      (ht : t ≤ 5*(iters r+1)) (h : p ∈ atTime (iters r+1) t) :
      (extend P r ha).Active (.inr (j,p)) (base P r c + 1 + t) := by
    rw [← e]
    exact (active P ha j p ht).mpr (Head.Timed.mem_atTime.mp h)
  refine ⟨{
    row := rows P y c
    row_card := rows_card P ha y hp c
    old_top := ?_
    old_cut := ?_
    old_free := ?_
    old_apart := ?_
    top := ?_
    cut := ?_
    free := ?_
    apart := ?_
    holes := fun t => B.holes (extend P r ha) y (base P r c + t)
    holes_zero := ?_
    holes_succ := ?_
    holes_card := ?_ },rfl⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := P.mem_side.mp hx
    rw [← hu j]
    exact hp.top_nat (.inl j.val)
  · intro i x hx
    obtain ⟨j,_,rfl⟩ := P.mem_side.mp hx
    rw [← hu j]
    exact hs.endpts i (.inl j.val)
  · intro x hx
    obtain ⟨j,e,rfl⟩ := P.mem_side.mp hx
    rw [← hu j]
    exact avoids P hp hs fixed (.inl j.val) e (Nat.zero_le _) (old_live j e)
  · intro x hx z hz ne
    obtain ⟨j,e,rfl⟩ := P.mem_side.mp hx
    obtain ⟨k,f,rfl⟩ := P.mem_side.mp hz
    have sep := hp.apart (old_live j e) (old_live k f) (fun h => ne (congrArg y h))
    change y (.inl j.val) + P.height j.val ≤ _ ∨ y (.inl k.val) + P.height k.val ≤ _ at sep
    rw [hu j,hu k] at sep
    exact sep
  · intro p x hx
    obtain ⟨j,_,rfl⟩ := (mem_rows P y).mp hx
    exact hp.top_nat (.inr (j,p))
  · intro i p x hx
    obtain ⟨j,_,rfl⟩ := (mem_rows P y).mp hx
    exact hs.endpts i (.inr (j,p))
  · intro p x hx
    obtain ⟨j,e,rfl⟩ := (mem_rows P y).mp hx
    have := Head.Timed.times p
    have live := new_live j e p (t := Head.Timed.start p) (by omega)
      (Head.Timed.mem_atTime.mpr ⟨le_rfl,this.1⟩)
    rw [Nat.add_assoc] at live
    exact avoids P hp hs fixed (.inr (j,p)) e (t := 1+Head.Timed.start p)
      (by unfold span; omega) live
  · intro t ht p hp' q hq x hx z hz ne
    obtain ⟨j,e,rfl⟩ := (mem_rows P y).mp hx
    obtain ⟨k,f,rfl⟩ := (mem_rows P y).mp hz
    refine hp.apart (new_live j e p ht hp') (new_live k f q ht hq) ?_
    intro eq
    exact ne.elim (fun h => h (congrArg y eq)) (fun h => h (congrArg Prod.snd (Sum.inr.inj eq)))
  · unfold Grid.Band.holes
    rw [occupied_crew P ha y c, fixed 0 (Nat.zero_le _), Nat.add_zero, crew_before P ha y hu c h.1 le_rfl]
  · intro t ht
    unfold Grid.Band.holes
    rw [occupied_crew P ha y c, fixed (1+t) (by unfold span; omega), ← Nat.add_assoc,
      crew_during P ha y c ht]
  · intro t ht
    exact hs.holes_card hp (load _ (by omega)) total

end DSA.Hardness.Arity
