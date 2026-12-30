/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinPhases
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Total charge to partially occupied boxes

In each phase count one charge per event slot and m charges at each
of its two boundaries. Charge a vacancy to every request in that box
present at either boundary. There are at most 2b such requests.
-/

namespace DSA.Join.Phases.Schedule
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] {m R b D : ℕ} (T : Schedule α m R)

noncomputable def fee (box : α → β) (b s : ℕ) (i : α) : ℕ :=
  if T.Vacant box b (box i) s then 1 else 0

noncomputable def charge (box : α → β) (b p : ℕ) (i : α) : ℕ :=
  m*T.fee box b (p*m) i + m*T.fee box b ((p+1)*m) i +
    ∑ x ∈ range m, T.fee box b (p*m+x+1) i

noncomputable def debt (box : α → β) (b p : ℕ) (i : α) : ℕ :=
  if i ∈ T.cohort p then T.charge box b p i else 0

variable {T} {box : α → β}

theorem Packing.vacancies (h : T.Packing box b D) (s : ℕ) :
    (∑ r ∈ (T.live s).image box, if T.Vacant box b r s then 1 else 0) ≤ D := by
  have he : (∑ r ∈ (T.live s).image box, (T.members box r s).card) = (T.live s).card := by
    simpa [members] using sum_fiberwise_of_maps_to
      (fun i hi => mem_image_of_mem box hi : ∀ i ∈ T.live s, box i ∈ (T.live s).image box)
      (fun _ => (1:ℕ))
  apply Nat.le_of_add_le_add_left (a := (T.live s).card)
  calc
    _ = ∑ r ∈ (T.live s).image box,
        ((T.members box r s).card + if T.Vacant box b r s then 1 else 0) := by
      rw [sum_add_distrib,he]
    _ ≤ ∑ _ ∈ (T.live s).image box, b := by
      apply sum_le_sum
      intro r _
      split
      · next hv => exact hv.2
      · simpa using h.cap r s
    _ ≤ _ := by simpa [mul_comm] using h.cost s

theorem Packing.live_fee (h : T.Packing box b D) (s t : ℕ) :
    (∑ i ∈ T.live t, T.fee box b s i) ≤ b*D := by
  let A := (T.live t).filter fun i => T.Vacant box b (box i) s
  have hm : ∀ i ∈ A, box i ∈ (T.live s).image box := by
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2.1
    exact mem_image.mpr ⟨j,(T.mem_members.mp hj).1,(T.mem_members.mp hj).2⟩
  have hh (r) : (∑ i ∈ A.filter (fun i => box i = r), (1:ℕ)) ≤
      b * (if T.Vacant box b r s then 1 else 0) := by
    by_cases hv : T.Vacant box b r s
    · simp [hv]
      apply le_trans _ (h.cap r t)
      apply card_le_card
      intro i hi
      obtain ⟨ha,hb⟩ := mem_filter.mp hi
      exact T.mem_members.mpr ⟨(mem_filter.mp ha).1,hb⟩
    · have he : A.filter (fun i => box i = r) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨ha,hb⟩ := mem_filter.mp hi
        exact hv (hb ▸ (mem_filter.mp ha).2)
      simp [he]
  simp only [fee,← sum_filter]
  rw [← sum_fiberwise_of_maps_to hm]
  exact (sum_le_sum (fun r _ => hh r)).trans
    (by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (h.vacancies s))

theorem Packing.cohort_fee (h : T.Packing box b D) (s p : ℕ) :
    (∑ i ∈ T.cohort p, T.fee box b s i) ≤ 2*b*D := by
  have he := sum_union_inter (s₁ := T.live (p*m)) (s₂ := T.live ((p+1)*m)) (f := T.fee box b s)
  have hl := h.live_fee s (p*m)
  have hr := h.live_fee s ((p+1)*m)
  rw [mul_assoc]
  unfold cohort
  omega

theorem Packing.phase_cost (h : T.Packing box b D) (p : ℕ) :
    (∑ i, T.debt box b p i) ≤ 6*m*(b*D) := by
  simp only [debt,← sum_filter]
  rw [show univ.filter (fun i => i ∈ T.cohort p) = T.cohort p by ext; simp]
  simp only [charge,sum_add_distrib,← mul_sum]
  rw [sum_comm]
  have hu : (∑ x ∈ range m, ∑ i ∈ T.cohort p, T.fee box b (p*m+x+1) i)
      ≤ m*(2*b*D) := by
    simpa using sum_le_card_nsmul (range m)
      (fun x => ∑ i ∈ T.cohort p, T.fee box b (p*m+x+1) i)
      (2*b*D) (fun x _ => h.cohort_fee _ _)
  have h₁ := Nat.mul_le_mul_left m (h.cohort_fee (p*m) p)
  have h₂ := Nat.mul_le_mul_left m (h.cohort_fee ((p+1)*m) p)
  exact (Nat.add_le_add (Nat.add_le_add h₁ h₂) hu).trans_eq (by ring)

end DSA.Join.Phases.Schedule
