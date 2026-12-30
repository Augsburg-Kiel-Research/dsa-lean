/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTime

@[expose] public section

/-!
# Snapshots of a long division

Local time 0 is the old final slot. One transition introduces the
head, waits and terminal. Each subsequent batch of five transitions
contains a merge and all four steps of one division.
-/

namespace DSA.Hardness.Arity
open Finset
open Spacing.Division (Kind live)
open Spacing.Division.Kind

variable {r b : ℕ} {J : Type} (P : Prefix J) (hb : 0 < b)

theorem active_old (r : ℕ) {t : ℕ} (ht : t ≤ P.T) (j : J) :
    (extend P r hb).Active (.inl j) t ↔ P.Active j t := by
  change (P.start j ≤ t ∧ t < oldStop P r j) ↔ _
  have := phase P r (P.red j)
  unfold Prefix.Active oldStop
  split <;> omega

theorem inactive_new {t : ℕ} (ht : t ≤ P.T) (j : P.Last) (p : Piece r) :
    ¬ (extend P r hb).Active (.inr (j,p)) t := by
  intro h
  have he : base P r (P.red j.val)+arrival p ≤ t := h.1
  have := phase P r (P.red j.val)
  have := times p
  omega

theorem old_in_round (r : ℕ) {t : ℕ} (ht : P.T ≤ t) (j : J) :
    (extend P r hb).Active (.inl j) t ↔ P.stop j = P.T+1 ∧ t ≤ base P r (P.red j) := by
  change (P.start j ≤ t ∧ t < oldStop P r j) ↔ _
  have := P.endBy j
  have := P.valid j
  unfold oldStop
  split <;> omega

theorem parent_active (r : ℕ) {t : ℕ} (ht : P.T ≤ t) (j : P.Last) :
    (extend P r hb).Active (.inl j.val) t ↔ t ≤ base P r (P.red j.val) :=
  (old_in_round P hb r ht j.val).trans (and_iff_right j.property)

theorem active (j : P.Last) (p : Piece r) {t : ℕ} (ht : t ≤ 5*(iters r+1)) :
    (extend P r hb).Active (.inr (j,p)) (base P r (P.red j.val)+1+t) ↔
      Head.Timed.Active p t := by
  change (base P r (P.red j.val)+arrival p ≤ _ ∧
    base P r (P.red j.val)+1+t < newStop P r j p) ↔ _
  have h := phase P r (P.red j.val)
  unfold arrival newStop survives leaving Head.Timed.Active
  simp only [decide_eq_true_eq]
  unfold span at h ⊢
  split <;> omega

theorem not_started (j : P.Last) (p : Piece r) {t : ℕ}
    (ht : t ≤ base P r (P.red j.val)) :
    ¬ (extend P r hb).Active (.inr (j,p)) t := by
  intro h
  have he : base P r (P.red j.val)+arrival p ≤ t := h.1
  have := times p
  omega

theorem persistent (j : P.Last) (p : Piece r) {t : ℕ}
    (hl : base P r (P.red j.val)+span r ≤ t) (hu : t ≤ P.T+2*span r) :
    (extend P r hb).Active (.inr (j,p)) t ↔ survives p = true := by
  change (base P r (P.red j.val)+arrival p ≤ t ∧ t < newStop P r j p) ↔ _
  have := times p
  unfold newStop survives
  simp only [decide_eq_true_eq]
  split <;> omega

theorem survives_iff (p : Piece r) :
    survives p = true ↔ Head.Timed.Active p (5*(iters r+1)) := by
  have := Head.Timed.times p
  rw [survives,decide_eq_true_eq]
  unfold leaving span Head.Timed.Active
  omega

open Head.Timed (atTime fixed job due Active start stop birth death) in
theorem during (i : Stage r) (z : Fin 5) :
    atTime (iters r+1) (5*i.val+1+z.val) = (live z).image (part i) ∪ fixed i := by
  ext p
  rw [Head.Timed.mem_atTime,mem_union]
  constructor
  · intro h
    rcases p with ⟨⟩ | j | ⟨j,k⟩
    · simp only [Active,start,stop] at h
      omega
    · right
      simp only [Active,start,stop] at h
      exact mem_union_right _ (mem_image.mpr ⟨j,mem_Ioi.mpr (by omega),rfl⟩)
    · rcases lt_trichotomy j i with lt | rfl | gt
      · right
        have hkl : k = first ∨ k = last := by
          cases k <;> simp [Active,start,stop,birth,death] at h ⊢ <;> omega
        apply mem_union_left
        rcases hkl with rfl | rfl
        · exact mem_union_left _ (mem_image.mpr ⟨j,mem_Iio.mpr lt,rfl⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨j,mem_Iio.mpr lt,rfl⟩)
      · left
        refine mem_image.mpr ⟨k,?_,rfl⟩
        fin_cases z <;> cases k <;> simp [Active,start,stop,birth,death,live] at h ⊢ <;> omega
      · have hb : 1 ≤ birth k := by cases k <;> decide
        simp only [Active,start] at h
        omega
  · rintro (hp|hp)
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
      exact Head.Timed.job_active i k z hk
    · exact Head.Timed.fixed_active i p hp _ (by omega) (by omega)

end DSA.Hardness.Arity
