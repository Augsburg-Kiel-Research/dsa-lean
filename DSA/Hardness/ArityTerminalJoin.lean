/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTerminalLocal
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# Summing tested windows over a band of chambers
-/

namespace DSA.Hardness.Arity.Phase
open Finset

variable {ι : Type} [Fintype ι] {H r a D d : ℕ} {B : Grid.Band ι H} {blocked R C : Finset ℕ}
    (P : Phase B r a D blocked R)

omit [Fintype ι] in
private theorem same_box {i j : ι} {x : ℕ} (hi : x ∈ box B i) (hj : x ∈ box B j) :
    i = j := by
  by_contra hn
  have := mem_Ico.mp hi
  have := mem_Ico.mp hj
  have := B.dis i j hn
  omega

private theorem boxes {F : ι → Finset ℕ} (sub : ∀ i, F i ⊆ box B i) :
    (univ.biUnion F).card = ∑ i, (F i).card := by
  refine card_biUnion ?_
  intro i _ j _ hn
  exact disjoint_left.mpr fun _ hi hj => hn (same_box (sub _ hi) (sub _ hj))

theorem box_budget (B : Grid.Band ι H) (X : Finset ℕ) :
    (∑ i, (box B i ∩ X).card) ≤ X.card := by
  rw [← boxes (F := fun i => box B i ∩ X) (fun _ => inter_subset_left)]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)

private theorem flatten {F : ι → Finset ℕ} {lo hi : ι → ℕ → ℕ}
    (sub : ∀ i, F i ⊆ box B i) (ok : ∀ i, P.Tight (lo i) (hi i) (F i)) :
    ∃ l u, P.Tight l u (univ.biUnion F) := by
  let T := univ.biUnion F
  have pick (x) (hx : x ∈ T) : ∃ l u, ∀ i, x ∈ F i → l = lo i x ∧ u = hi i x := by
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    refine ⟨lo j x,hi j x,fun i hi => ?_⟩
    rw [same_box (sub _ hj) (sub _ hi)]
    exact ⟨rfl,rfl⟩
  choose! l u eq using pick
  have data (x) (hx : x ∈ T) :
      ∃ i, x ∈ F i ∧ l x = lo i x ∧ u x = hi i x := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact ⟨i,hi,eq x hx i hi⟩
  have wall (i) (x) (hx : x ∈ F i) :
      (B.c i).lo ≤ lo i x ∧ hi i x ≤ (B.c i).hi := by
    obtain ⟨j,hj⟩ := (ok i).chamber x hx
    have := (ok i).inside x hx
    have e := same_box (sub i hx) (j := j) (mem_Ico.mpr (by omega))
    subst j
    exact hj
  refine ⟨l,u,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,a,b⟩ := data x hx
    rw [a,b]
    exact (ok i).low x hi
  · intro x hx
    obtain ⟨i,hi,a,b⟩ := data x hx
    rw [a,b]
    exact (ok i).high x hi
  · intro x hx
    obtain ⟨i,hi,a,b⟩ := data x hx
    rw [a,b]
    exact (ok i).inside x hi
  · intro x hx
    obtain ⟨i,hi,a,b⟩ := data x hx
    rw [a,b]
    exact (ok i).chamber x hi
  · intro x hx y hy hn
    obtain ⟨i,hx,a,b⟩ := data x hx
    obtain ⟨j,hy,c,d⟩ := data y hy
    rw [a,b,c,d]
    by_cases e : i = j
    · subst j
      exact (ok i).apart x hx y hy hn
    have := wall i x hx
    have := wall j y hy
    have := B.dis i j e
    omega
  · intro x hx
    obtain ⟨i,hi,a,b⟩ := data x hx
    rw [a,b]
    exact (ok i).clear x hi
  · intro x hx
    obtain ⟨i,hi,a,b⟩ := data x hx
    rw [a,b]
    exact (ok i).cut x hi

theorem tested (hr : 0 < r) (ha : 0 < a) (hd : 0 < d)
    (he : blocked = cells C d) (hc : ∀ i, ∀ y ∈ C, (B.c i).cut y d) :
    ∃ (l u : ℕ → ℕ) (T : Finset ℕ), P.Tight l u T ∧
      (∑ i, (singles B i R C).card)*a ≤ T.card*a + 2*D ∧
      T.card ≤ totalScore B (P.output true ∪ P.output false) C := by
  have hw : 0 < 21*(r*a) := Nat.mul_pos (by decide) (Nat.mul_pos hr ha)
  choose lo hi e using fun i => P.enclose i hw ha hd he (hc i)
  choose F ok sub loss gain using fun i => (e i).test hr ha
  obtain ⟨l,u,h⟩ := P.flatten sub ok
  refine ⟨l,u,univ.biUnion F,h,?_,?_⟩
  · have s := sum_le_sum (s := univ) (fun i _ => loss i)
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul] at s
    have old := (box_budget B (P.holes 0)).trans_eq (P.holes_card 0 (Nat.zero_le _))
    have fin := (box_budget B (P.holes (span r))).trans_eq (P.holes_card _ le_rfl)
    rw [boxes sub]
    omega
  · rw [boxes sub,totalScore_eq]
    exact sum_le_sum fun i _ => gain i

end DSA.Hardness.Arity.Phase
