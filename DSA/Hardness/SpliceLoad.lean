/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Splice

@[expose] public section

/-!
# Load and peak after appending the tests

Each slot in the second part carries the suffix load plus the same
contribution from the blue requests. Even an empty suffix has a first
slot, so the exact peak formula needs no nonemptiness hypothesis.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {J : Type} [Fintype J] (P : Prefix J) {w H t K : ℕ}

def blues : Finset J := univ.filter P.Blue

@[simp] theorem mem_blues {j : J} : j ∈ P.blues ↔ P.Blue j := by simp [blues]

def blueLoad := ∑ j ∈ P.blues, P.height j

theorem blueLoad_eq (hu : P.Uniform w) : P.blueLoad = P.blues.card * w := by
  apply sum_const_nat
  intro j hj
  exact hu ⟨j,(P.mem_blues.mp hj).1⟩

theorem side_blues (y : J → ℕ) : P.side y false = P.blues.image y := by
  ext x
  rw [P.mem_side, mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    exact ⟨j.val,P.mem_blues.mpr ⟨j.property,hj⟩,e⟩
  · rintro ⟨j,hj,e⟩
    have h := P.mem_blues.mp hj
    exact ⟨⟨j,h.1⟩,h.2,e⟩

theorem blues_card {y : J → ℕ} (hp : P.Packed y H) :
    P.blues.card = (P.side y false).card := by
  rw [P.side_blues]
  symm
  apply card_image_of_injOn
  intro i hi j hj e
  exact congrArg Subtype.val (P.last_injective hp
    (a₁ := ⟨i,(P.mem_blues.mp hi).1⟩) (a₂ := ⟨j,(P.mem_blues.mp hj).1⟩) e)

/-- The peak over rational times occurs at an integral slot within the
declared horizon. This includes the case of no requests. -/
theorem peak_at_slot : ∃ t : ℕ, t ≤ P.T ∧ P.input.peak = P.input.load t := by
  have hm : P.input.peak ∈ insert (0 : ℚ)
      (univ.image (fun i => P.input.load (P.input.start i))) := max'_mem _ _
  rcases mem_insert.mp hm with hz | hi
  · exact ⟨0,Nat.zero_le _,le_antisymm (hz.le.trans (P.input.load_nonneg _))
      (P.input.load_le_peak _)⟩
  obtain ⟨i,_,e⟩ := mem_image.mp hi
  exact ⟨P.start i,Nat.le_of_lt_succ ((P.valid i).trans_le (P.endBy i)),e.symm⟩

variable {I : Type} [Fintype I] (S : Prefix I)

theorem splice_left_load (ht : t ≤ P.T) :
    (P.splice S).input.load t = P.input.load t := by
  simp only [Instance.load, Instance.live, sum_filter, active_iff, Fintype.sum_sum_type,
    P.splice_old_active S ht, P.splice_not_new S ht, ite_false, sum_const_zero, add_zero]
  rfl

theorem splice_right_load (ht : t ≤ S.T) :
    (P.splice S).input.load (P.T+1+t : ℕ) = (P.blueLoad : ℚ) + S.input.load t := by
  simp only [Instance.load, Instance.live, blueLoad, blues, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, sum_filter,
    active_iff, Fintype.sum_sum_type, P.splice_blue_active S ht, P.splice_new_active S]
  rfl

/-- An exact expression for the peak, without assuming constant load
or a common terminal height in the prefix. -/
theorem splice_peak_eq :
    (P.splice S).input.peak = max P.input.peak ((P.blueLoad : ℚ) + S.input.peak) := by
  apply le_antisymm
  · obtain ⟨u,hu,e⟩ := (P.splice S).peak_at_slot
    change u ≤ P.T+1+S.T at hu
    rw [e]
    by_cases h : u ≤ P.T
    · rw [P.splice_left_load S h]
      exact le_max_of_le_left (P.input.load_le_peak _)
    · obtain ⟨v,hv,rfl⟩ : ∃ v, v ≤ S.T ∧ u = P.T+1+v := ⟨u-(P.T+1),by omega,by omega⟩
      rw [P.splice_right_load S hv]
      exact le_max_of_le_right (add_le_add_right (S.input.load_le_peak _) _)
  · apply max_le
    · obtain ⟨u,hu,e⟩ := P.peak_at_slot
      rw [e, ← P.splice_left_load S hu]
      exact (P.splice S).input.load_le_peak _
    · obtain ⟨v,hv,e⟩ := S.peak_at_slot
      rw [e, ← P.splice_right_load S hv]
      exact (P.splice S).input.load_le_peak _

theorem splice_peak (hP : ∀ t : ℕ, t ≤ P.T → P.input.load t = K)
    (hS : ∀ t : ℕ, t ≤ S.T → (P.blueLoad : ℚ) + S.input.load t ≤ K) :
    (P.splice S).input.peak = K := by
  obtain ⟨u,hu,eu⟩ := P.peak_at_slot
  obtain ⟨v,hv,ev⟩ := S.peak_at_slot
  rw [P.splice_peak_eq S, eu, ev, hP u hu, max_eq_left (hS v hv)]

end DSA.Hardness.Prefix
