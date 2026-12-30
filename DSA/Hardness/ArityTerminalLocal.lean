/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTerminalSlice

@[expose] public section

/-!
# Counting tested windows in one chamber

A candidate that passes the vacancy checks at both ends of a phase
provides a distinct run among the newly produced jobs. Only the
stationary separators enter this count.
-/

namespace DSA.Hardness.Arity.Phase
open Finset

variable {ι : Type} {H r a D d : ℕ} {B : Grid.Band ι H} {blocked R C : Finset ℕ}
    {P : Phase B r a D blocked R} {i : ι} {lo hi : ℕ → ℕ}

private theorem budget (e : P.Enclosed C i lo hi) (v : Finset ℕ) :
    (∑ x ∈ singles B i R C, (Ico (lo x) (hi x) ∩ v).card) ≤
      (box B i ∩ v).card := by
  have ds : (↑(singles B i R C) : Set ℕ).PairwiseDisjoint
      (fun x => Ico (lo x) (hi x) ∩ v) := by
    intro x hx y hy hn
    refine disjoint_left.mpr ?_
    intro z h h'
    have := mem_Ico.mp (mem_inter.mp h).1
    have := mem_Ico.mp (mem_inter.mp h').1
    rcases e.apart x hx y hy hn with j | j <;> omega
  refine (card_biUnion ds).symm.le.trans (card_le_card (biUnion_subset.mpr ?_))
  intro x hx z hz
  have := e.chamber x hx
  have := mem_Ico.mp (mem_inter.mp hz).1
  exact mem_inter.mpr ⟨mem_Ico.mpr (by omega),(mem_inter.mp hz).2⟩

private theorem hit (e : P.Enclosed C i lo hi) (hr : 0 < r) (ha : 0 < a)
    (x : ℕ) (hx : x ∈ singles B i R C)
    (hf : (Ico (lo x) (hi x) ∩ P.holes (span r)).card < a) :
    ∃ y ∈ box B i ∩ (P.output true ∪ P.output false),
      bucket (box B i ∩ C) y = bucket (box B i ∩ C) x := by
  have hw : a ≤ 21*(r*a) := by have := Nat.mul_le_mul_right a hr; omega
  have := e.inside x hx
  have ne : ¬ Ico (lo x) (hi x) ⊆ P.holes (span r) := by
    intro sub
    rw [inter_eq_left.mpr sub,Nat.card_Ico] at hf
    omega
  obtain ⟨z,hz,hfree⟩ := not_subset.mp ne
  have h := mem_Ico.mp hz
  have ⟨l,u⟩ := e.chamber x hx
  have inside : z ∈ box B i := mem_Ico.mpr (by omega)
  have notwall := B.clear i z inside
  have notblock := disjoint_left.mp (e.clear x hx) hz
  have top : z ∈ range H := mem_range.mpr (h.2.trans_le (u.trans (B.high i)))
  rw [span,P.holes_succ _ le_rfl] at hfree
  have busy' : z ∈ busy P.row a (5*(iters r+1)) := by
    by_contra miss
    exact hfree (mem_sdiff.mpr ⟨top,fun q => (mem_union.mp q).elim notwall
      (fun p => (mem_union.mp p).elim notblock miss)⟩)
  obtain ⟨p,hp,y,hy,yl,yu⟩ := mem_busy.mp busy'
  have := e.cut x hx p y hy
  have endp := (survives_iff p).mpr (Head.Timed.mem_atTime.mp hp)
  exact ⟨y,mem_inter.mpr ⟨mem_Ico.mpr (by omega),
    P.mem_outputs.mpr ⟨⟨p,endp⟩,hy⟩⟩,
    (e.quiet x hx).same (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))⟩

theorem Enclosed.test (e : P.Enclosed C i lo hi) (hr : 0 < r) (ha : 0 < a) :
    ∃ T : Finset ℕ, P.Tight lo hi T ∧ T ⊆ box B i ∧
      (singles B i R C).card*a ≤ T.card*a + ((box B i ∩ P.holes 0).card +
        (box B i ∩ P.holes (span r)).card) ∧
      T.card ≤ score (box B i ∩ (P.output true ∪ P.output false)) (box B i ∩ C) := by
  let cost (x) := (Ico (lo x) (hi x) ∩ P.holes 0).card +
    (Ico (lo x) (hi x) ∩ P.holes (span r)).card
  let T := (singles B i R C).filter (fun x => cost x < a)
  have old {x} (hx : x ∈ T) := (mem_filter.mp hx).1
  have small {x} (hx : x ∈ T) := (mem_filter.mp hx).2
  have pos : 0 < 21*(r*a) := Nat.mul_pos (by decide) (Nat.mul_pos hr ha)
  have costLe : (∑ x ∈ singles B i R C, cost x) ≤
      (box B i ∩ P.holes 0).card + (box B i ∩ P.holes (span r)).card := by
    unfold cost
    rw [sum_add_distrib]
    exact Nat.add_le_add (budget e _) (budget e _)
  refine ⟨T,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · intro x hx
    rw [Nat.mul_assoc]
    have := e.inside x (old hx)
    omega
  · intro x hx
    rw [Nat.mul_assoc]
    have := e.width x (old hx)
    have h := small hx
    unfold cost at h
    omega
  · intro x hx
    have := e.inside x (old hx)
    exact ⟨by omega,by omega,(mem_inter.mp (mem_solo.mp (old hx)).1).2⟩
  · exact fun x hx => ⟨i,e.chamber x (old hx)⟩
  · exact fun x hx y hy => e.apart x (old hx) y (old hy)
  · exact fun x hx => e.clear x (old hx)
  · exact fun x hx => e.cut x (old hx)
  · exact fun _ hx => (mem_inter.mp (mem_solo.mp (old hx)).1).1
  · exact filter_loss _ (fun x => cost x < a) cost costLe (fun _ _ h => le_of_not_gt h)
  · apply card_le_card_of_injOn (bucket (box B i ∩ C))
    · intro x hx
      have h := small hx
      unfold cost at h
      exact mem_image.mpr (hit e hr ha x (old hx) (by omega))
    · intro x hx y hy he
      exact (mem_solo.mp (old hy)).2 x (mem_solo.mp (old hx)).1 he

end DSA.Hardness.Arity.Phase
