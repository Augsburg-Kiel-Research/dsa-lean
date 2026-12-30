/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Triples
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Decoding a partial matching

A missing cycle position permits us to choose the variable by majority.
Each such choice falsifies at most half the occurrences of its variable.
Unmatched first pairs are charged separately to their own missing slots.
-/

namespace DSA.Hardness.Triples
open Finset

variable {M V b : ℕ} (F : Formula M V) (C : Cycle F) (A : Finset (Row M))

private def occs (v : Fin V) := univ.filter (fun i => F.var i = v)

private def misses (v : Fin V) (d : Bool) :=
  (occs F v).filter (fun i => d ≠ F.want i)

private def majority (v : Fin V) :=
  decide ((misses F v true).card ≤ (misses F v false).card)

private theorem few_misses (hb : F.Bounded b) (v : Fin V) :
    (misses F v (majority F v)).card ≤ b / 2 := by
  have eq : (misses F v true).card + (misses F v false).card = (occs F v).card := by
    have eq := card_filter_add_card_filter_not (s := occs F v) (fun i => true ≠ F.want i)
    simpa [misses] using eq
  have hs : (occs F v).card ≤ b := hb v
  unfold majority
  by_cases h : (misses F v true).card ≤ (misses F v false).card
  · rw [decide_eq_true h]
    omega
  · rw [decide_eq_false h]
    omega

private def holes := (univ : Finset (Slot M)) \ A.image Y

private def broken (v : Fin V) : Prop :=
  ∃ i, F.var i = v ∧ Sum.inl i ∈ holes A

private noncomputable def assignment (v : Fin V) : Bool := by
  classical
  exact if broken F A v then majority F v
    else decide (∃ i, F.var i = v ∧ cyc i true ∈ A)

private theorem covered {s : Slot M} (h : s ∉ holes A) :
    ∃ r ∈ A, Y r = s :=
  mem_image.mp (by exact Classical.byContradiction fun hn => h (mem_sdiff.mpr ⟨mem_univ _,hn⟩) : s ∈ A.image Y)

private theorem cycle_choice {v : Fin V} (hv : ¬broken F A v)
    (i : Occ M) (hi : F.var i = v) : ∃ d, cyc i d ∈ A := by
  obtain ⟨r, hr, he⟩ := covered A (s := .inl i) (fun h => hv ⟨i,hi,h⟩)
  rcases r with ⟨j,d⟩ | (j | ⟨j,k,d⟩)
  · have hj : j = i := Sum.inl.inj he
    subst j
    exact ⟨d,hr⟩
  · cases he
  · cases he

private theorem first_choice {c : Fin M} (hc : Sum.inr (.inl c) ∉ holes A) :
    ∃ j, first (c,j) ∈ A := by
  obtain ⟨r, hr, he⟩ := covered A hc
  rcases r with ⟨j,d⟩ | (⟨c',j⟩ | ⟨j,k,d⟩)
  · cases he
  · have hj : c' = c := Sum.inl.inj (Sum.inr.inj he)
    subst c'
    exact ⟨j,hr⟩
  · cases he

private theorem propagate (h : Matching F C A) {v : Fin V} (hv : ¬broken F A v)
    {i : Occ M} (hi : F.var i = v) (ht : cyc i true ∈ A) (n : ℕ) :
    F.var ((C.next^[n]) i) = v ∧ cyc ((C.next^[n]) i) true ∈ A := by
  induction n with
  | zero => exact ⟨hi,ht⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hv' := (C.same _).trans ih.1
    refine ⟨hv', ?_⟩
    obtain ⟨d,hd⟩ := cycle_choice F A hv _ hv'
    cases d with
    | true => exact hd
    | false =>
      have he := h.z ih.2 hd (by rfl)
      simp [cyc] at he

private theorem fixed (h : Matching F C A) (i : Occ M) (hv : ¬broken F A (F.var i)) :
    cyc i (assignment F A (F.var i)) ∈ A := by
  classical
  rw [assignment, ite_eq_right hv]
  by_cases ht : ∃ j, F.var j = F.var i ∧ cyc j true ∈ A
  · rw [decide_eq_true ht]
    obtain ⟨j,hj,hjt⟩ := ht
    obtain ⟨n,hn⟩ := C.reach _ _ hj
    exact hn ▸ (propagate F C A h hv hj hjt n).2
  · rw [decide_eq_false ht]
    obtain ⟨d,hd⟩ := cycle_choice F A hv i rfl
    cases d
    · exact hd
    · exact (ht ⟨i,rfl,hd⟩).elim

private def affected : Slot M → Finset (Fin M)
  | .inl i => (misses F (F.var i) (majority F (F.var i))).image Prod.fst
  | .inr (.inl c) => {c}
  | .inr (.inr _) => ∅

private theorem affected_bound (hb : F.Bounded b) (s : Slot M) :
    (affected F s).card ≤ max 1 (b/2) := by
  rcases s with i | (c | x)
  · exact card_image_le.trans ((few_misses F hb _).trans (le_max_right _ _))
  · simp [affected]
  · simp [affected]

private theorem charge (h : Matching F C A) :
    F.violated (assignment F A) ⊆ (holes A).biUnion (affected F) := by
  classical
  intro c hc
  apply mem_biUnion.mpr
  by_cases hm : Sum.inr (.inl c) ∈ holes A
  · exact ⟨_,hm,by simp [affected]⟩
  obtain ⟨j,hj⟩ := first_choice A hm
  let i := (c,j)
  have hbad : assignment F A (F.var i) ≠ F.want i := (mem_filter.mp hc).2 j
  by_cases hv : broken F A (F.var i)
  · rw [assignment, ite_eq_left hv] at hbad
    obtain ⟨k,hk,hole⟩ := hv
    refine ⟨_,hole,?_⟩
    rw [affected,hk]
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hbad⟩,rfl⟩
  · have he : assignment F A (F.var i) = !F.want i := by
      revert hbad
      cases assignment F A (F.var i) <;> cases F.want i <;> decide
    have eq := h.x (fixed F C A h i hv) hj (by
      change (i, assignment F A (F.var i)) = (i,!F.want i)
      rw [he])
    cases eq

/-- A matching of deficit μ yields an assignment violating at most
max(1, ⌊b/2⌋) μ clauses, even with repeated literals or unused variables. -/
theorem sound (h : Matching F C A) (hb : F.Bounded b) :
    ∃ a : Fin V → Bool, (F.violated a).card ≤ max 1 (b/2) * (6*M - A.card) := by
  have hsize : (holes A).card = 6*M - A.card := by
    rw [holes, card_sdiff_of_subset (subset_univ _), card_univ, slot_card,
      card_image_of_injOn h.y]
  refine ⟨assignment F A, (card_le_card (charge F C A h)).trans (card_biUnion_le.trans ?_)⟩
  have ht := sum_le_card_nsmul (holes A) (fun s => (affected F s).card)
    (max 1 (b/2)) (fun s _ => affected_bound F hb s)
  rw [← hsize, Nat.mul_comm]
  exact ht

end DSA.Hardness.Triples
