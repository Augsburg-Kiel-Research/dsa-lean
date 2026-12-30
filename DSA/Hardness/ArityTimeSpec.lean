/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeBuild
public import DSA.Hardness.ArityTimeLoad
public import DSA.Hardness.HeightsReduction

@[expose] public section

/-!
# Dimensions, height alphabet and total load of the odd-arity tree
-/

namespace DSA.Hardness.Arity
open Finset

variable {J : Type} (R : Type) [Fintype R] {r b : ℕ}

def alphabet : Finset ℕ := {9,12,21,22,30,33,34,41,42,63,64}

theorem alphabet_mem (p : Piece r) : units p ∈ alphabet := by
  rcases p with ⟨⟩ | i | ⟨i,k⟩
  · exact show 22 ∈ alphabet by decide
  · simp only [units,bonus]
    split <;> decide
  · cases k <;> simp only [units,size,bonus] <;> (try split) <;> decide

theorem distinct_next [Fintype J] (P : Prefix J) (r : ℕ) (hb : 0 < b) :
    (extend P r hb).heights.card ≤ P.heights.card+11 := by
  have sub : (extend P r hb).heights ⊆ P.heights ∪ alphabet.image (· * b) := by
    intro x hx
    obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
    apply mem_union.mpr
    rcases i with i | ⟨i,p⟩
    · exact .inl (Prefix.mem_heights.mpr ⟨i,rfl⟩)
    · exact .inr (mem_image.mpr ⟨_,alphabet_mem p,rfl⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (by decide)) _))

theorem duration (hr : 7 ≤ r ∧ r%2=1) : 2*span r = 5*r-3 := by
  have := width hr
  unfold span
  omega

structure Spec (r t b : ℕ) (U : Prefix.Built) : Prop where
  time : U.P.T = (5*r-3)*t
  jobs : Fintype.card U.J ≤ 5*(Fintype.card R*r^t)
  terminals : Fintype.card U.P.Last = Fintype.card R*r^t
  red : 2*(Grid.reds U.P).card = Fintype.card R*r^t + Fintype.card R
  uniform : U.P.Uniform (21*b)
  max : U.P.heightBound (21*b*r^t)
  distinct : U.P.heights.card ≤ 11*t+1
  full : ∀ z : ℕ, z ≤ U.P.T → U.P.input.load z = ((Fintype.card R*(21*b*r^t) : ℕ) : ℚ)

theorem initial_spec (r : ℕ) (hb : 0 < b) :
    Spec R r 0 b (Grid.plain R (show 0 < 21*b by omega)) := by
  have h : 0 < 21*b := by omega
  constructor
  · simp [Grid.plain]
  · change Fintype.card R ≤ _
    rw [pow_zero,mul_one]
    omega
  · rw [pow_zero,mul_one]
    exact Fintype.card_congr ⟨Subtype.val, fun i => ⟨i,rfl⟩, fun _ => rfl, fun _ => rfl⟩
  · rw [Grid.plain_red,pow_zero,mul_one]
    omega
  · exact Grid.plain_uniform _ _
  · intro j
    change 21*b ≤ _
    simp
  · apply le_trans (b := ({21*b} : Finset ℕ).card)
    · apply card_le_card
      intro x hx
      obtain ⟨i,rfl⟩ := Prefix.mem_heights.mp hx
      exact mem_singleton.mpr rfl
    · simp
  · rw [pow_zero,mul_one]
    exact Grid.plain_load R h

theorem grow_spec {t : ℕ} (hr : 7 ≤ r ∧ r%2=1) (U : Prefix.Built)
    (hb : 0 < b) (s : Spec R r t (r*b) U) : Spec R r (t+1) b (grow U r hb) := by
  have hu : U.P.Uniform (21*r*b) := by rw [Nat.mul_assoc]; exact s.uniform
  have hw : 21*b*r^(t+1) = 21*(r*b)*r^t := by rw [pow_succ]; ring
  have hn : Fintype.card R*r^(t+1) = Fintype.card U.P.Last * r := by
    rw [s.terminals,pow_succ,Nat.mul_assoc]
  have h := width hr
  constructor
  · change U.P.T + 2*span r = _
    rw [s.time,duration hr,Nat.mul_succ]
  · change Fintype.card (Next U.P r) ≤ _
    rw [next_card, hn]
    have hj : Fintype.card U.J ≤ Fintype.card U.P.Last * 5 := by
      rw [s.terminals, Nat.mul_comm _ 5]
      exact s.jobs
    refine (Nat.add_le_add_right hj _).trans ?_
    rw [← Nat.mul_add, Nat.mul_comm 5, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  · rw [hn]
    exact last_card U.P hr hb
  · change 2*(Grid.reds (extend U.P r hb)).card = _
    rw [reds_next,hn,Nat.mul_add,Nat.mul_left_comm 2,s.red,← s.terminals,
      ← Nat.add_assoc,← Nat.mul_succ, Nat.succ_eq_add_one,h]
  · exact next_uniform U.P r hb
  · rw [hw]
    rintro (j | ⟨j,p⟩)
    · exact s.max j
    · change units p * b ≤ _
      have h₀ : units p ≤ 21*r := (sizes p).2.trans (by omega)
      exact (Nat.mul_le_mul_right b h₀).trans (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  · exact (distinct_next U.P r hb).trans (by have := s.distinct; omega)
  · intro z hz
    rw [hw]
    exact (extend_load U.P hr hb hu z hz).trans (s.full _ (min_le_right _ _))

theorem specification (r : ℕ) (hr : 7 ≤ r ∧ r%2=1) (t : ℕ) (hb : 0 < b) :
    Spec R r t b (build R r hr t b hb) := by
  induction t generalizing b with
  | zero => exact initial_spec R r hb
  | succ t ih => exact grow_spec R hr _ hb (ih (Nat.mul_pos (by omega) hb))

end DSA.Hardness.Arity
