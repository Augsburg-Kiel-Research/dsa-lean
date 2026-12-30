/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCharges

@[expose] public section

/-!
# Boundary charges

An undercharged request must end its arrival phase in a full box
that was empty at the start of the phase. Any other member of the
box then arrived in the same phase. Different departure phases
would incur a boundary charge at the earlier departure.
-/

namespace DSA.Join.Phases.Schedule
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] {m R b D : ℕ} (T : Schedule α m R)

def Cheap (box : α → β) (b : ℕ) (i : α) : Prop :=
  ∀ p < R, i ∈ T.cohort p → T.charge box b p i < T.w i

variable {T} {box : α → β} {i j : α} {s t p : ℕ} {r : β}

theorem Packing.vacant (h : T.Packing box b D) (hs : T.live s ⊆ T.live t)
    (hi : i ∈ T.live s) (hj : j ∈ T.live t) (hn : j ∉ T.live s)
    (he : box i = r) (hf : box j = r) : T.Vacant box b r s := by
  refine ⟨⟨i,T.mem_members.mpr ⟨hi,he⟩⟩,lt_of_lt_of_le (card_lt_card ?_) (h.cap r t)⟩
  constructor
  · intro k hk
    obtain ⟨ha,hb⟩ := T.mem_members.mp hk
    exact T.mem_members.mpr ⟨hs ha,hb⟩
  · intro hg
    exact hn (T.mem_members.mp (hg (T.mem_members.mpr ⟨hj,hf⟩))).1

theorem Cheap.boundary (hc : T.Cheap box b i) (hp : p < R) (hi : i ∈ T.cohort p) :
    ¬T.Vacant box b (box i) (p*m) ∧ ¬T.Vacant box b (box i) ((p+1)*m) := by
  have hh := (hc p hp hi).trans_le (T.wb i)
  unfold charge at hh
  constructor
  · intro hv
    have he : T.fee box b (p*m) i = 1 := ite_eq_left hv
    rw [he,mul_one] at hh
    omega
  · intro hv
    have he : T.fee box b ((p+1)*m) i = 1 := ite_eq_left hv
    rw [he,mul_one] at hh
    omega

omit [Fintype α] in
theorem enter_bound (T : Schedule α m R) (i) : T.enter i < R :=
  (T.ordered i).trans (T.bound i)

theorem at_enter (T : Schedule α m R) (i) : i ∈ T.cohort (T.enter i) :=
  mem_union_right _ (T.arrival i)

theorem at_leave (T : Schedule α m R) (i) : i ∈ T.cohort (T.leave i) :=
  mem_union_left _ (T.departure i)

theorem Cheap.partner (hc : T.Cheap box b i) (h : T.Packing box b D) (hb : 2 ≤ b) :
    ∃ j, j ≠ i ∧ box j = box i ∧ T.enter j = T.enter i := by
  obtain ⟨hl,hr⟩ := hc.boundary (T.enter_bound i) (T.at_enter i)
  let A := T.members box (box i) ((T.enter i+1)*m)
  have hi : i ∈ A := T.mem_members.mpr ⟨T.arrival i,rfl⟩
  have ha : 1 < A.card := hb.trans (le_of_not_gt fun hlt => hr ⟨⟨i,hi⟩,hlt⟩)
  have hex : ∃ j ∈ A, j ≠ i := by
    obtain ⟨j,k,hj,hk,hjk⟩ := one_lt_card_iff.mp ha
    by_cases hn : j = i
    · exact ⟨k,hk,by rw [← hn]; exact hjk.symm⟩
    · exact ⟨j,hj,hn⟩
  obtain ⟨j,hj,hne⟩ := hex
  obtain ⟨hj',he⟩ := T.mem_members.mp hj
  refine ⟨j,hne,he,?_⟩
  obtain ⟨hs,ht⟩ := T.endpoint.mp hj'
  by_contra hn
  have hk : j ∈ T.live (T.enter i*m) := T.endpoint.mpr ⟨by omega,by omega⟩
  have hu := T.increasing (T.odd i) le_rfl (Nat.mul_le_mul_right m (Nat.le_succ _))
  exact hl (h.vacant hu hk (T.arrival i) (by rw [endpoint]; omega) he rfl)

theorem different_departure (h : T.Packing box b D) (he : T.enter j = T.enter i)
    (hf : T.leave j < T.leave i) (hg : box j = box i) :
    T.Vacant box b (box i) ((T.leave j+1)*m) ∧ i ∈ T.cohort (T.leave j) := by
  have hh := T.ordered j
  have hi : i ∈ T.live ((T.leave j+1)*m) := T.endpoint.mpr ⟨by omega,hf⟩
  have hs := T.decreasing (T.even j) (Nat.mul_le_mul_right m (Nat.le_succ _)) le_rfl
  exact ⟨h.vacant hs hi (T.departure j) (by rw [endpoint]; omega) rfl hg,mem_union_right _ hi⟩

theorem Cheap.same_leave (hc : T.Cheap box b i) (h : T.Packing box b D)
    (he : T.enter j = T.enter i) (hg : box j = box i) : T.leave j = T.leave i := by
  rcases lt_trichotomy (T.leave j) (T.leave i) with hl|hl|hl
  · obtain ⟨hv,hi⟩ := different_departure h he hl hg
    exact False.elim ((hc.boundary (T.bound j) hi).2 hv)
  · exact hl
  · have hv := (different_departure h he.symm hl hg.symm).1
    rw [hg] at hv
    exact False.elim ((hc.boundary (T.bound i) (T.at_leave i)).2 hv)

end DSA.Join.Phases.Schedule
