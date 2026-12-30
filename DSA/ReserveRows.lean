/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveSampling

/-!
# Simultaneous fixing for bounded contributions of the rows

All row functions are measured in units of one row width. They may share
every random choice in their row, subject only to the incidence bound.
The theorem supplies one assignment attaining all two-sided estimates.
-/

@[expose] public section

namespace DSA.Reserve.Fixing

open Finset

variable {K I V G E J : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable [Fintype V] [Nonempty V]

def mean (f : V → K) := (∑ v, f v) / (Fintype.card V : K)

def centered (f : V → K) (v : V) := f v - mean f

theorem center_zero (f : V → K) : ∑ v, centered f v = 0 := by
  have hn : (0 : K) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  simp only [centered, mean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hn.ne', sub_self]

theorem center_bound (f : V → K) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) (v : V) :
    -1 ≤ centered f v ∧ centered f v ≤ 1 := by
  have hn : (0 : K) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 ≤ mean f := div_nonneg (sum_nonneg fun x _ => (hf x).1) hn.le
  have hu : mean f ≤ 1 := by
    apply (div_le_iff₀ hn).mpr
    apply (sum_le_sum (s := univ) (fun x _ => (hf x).2)).trans
    simp
  unfold centered
  constructor <;> linarith [hf v]

/-- Every variable is selected independently per row before conditioning.
Event e may only inspect groups in its scope. -/
structure Rows (K I V G E J : Type*) [Field K] [LinearOrder K] where
  scope : E → Finset G
  value : E → J → I → (G → V) → K
  range : ∀ e j i x, 0 ≤ value e j i x ∧ value e j i x ≤ 1
  local_value : ∀ e j i x y, (∀ g ∈ scope e, x g = y g) → value e j i x = value e j i y

namespace Rows

variable [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] [Fintype E] [Fintype J]
variable (B : Rows K I V G E J)

def deviation (e : E) (j : J) (y : G → I → V) :=
  ∑ i, centered (B.value e j i) (fun g => y g i)

def system (ξ : K) : System G (I → V) E where
  scope := B.scope
  bad e y := decide (∃ j, (Fintype.card I : K) * ξ ≤ B.deviation e j y ∨
    (Fintype.card I : K) * ξ ≤ - B.deviation e j y)
  local_event e x y h := by
    have eq (j : J) : B.deviation e j x = B.deviation e j y := by
      apply sum_congr rfl
      intro i _
      unfold centered
      rw [B.local_value e j i (fun g => x g i) (fun g => y g i)
        (fun g hg => congrFun (h g hg) i)]
    simp only [eq]

/-- Use two signs per test for the two deviation directions. -/
def tests (ξ : K) (e : E) :
    Tests K G I V (J × Bool) ξ ((B.system ξ).bad e) where
  score jb i v :=
    if jb.2 then centered (B.value e jb.1 i) v else - centered (B.value e jb.1 i) v
  zero jb i := by
    cases jb with
    | mk j sign => cases sign <;> simp [center_zero]
  lo jb i v := by
    have h := center_bound (B.value e jb.1 i) (B.range e jb.1 i) v
    split <;> linarith
  hi jb i v := by
    have h := center_bound (B.value e jb.1 i) (B.range e jb.1 i) v
    split <;> linarith
  fail y hy := by
    obtain ⟨j,hj⟩ := of_decide_eq_true hy
    rcases hj with hj | hj
    · exact ⟨(j,true),hj⟩
    · exact ⟨(j,false),by simpa [deviation] using hj⟩

/-- All estimates can be satisfied at once, independently of the size of
the ambient set of events. Each value is normalized to lie in [0,1]. -/
theorem simultaneous {S : ℕ} (hS : 8 ≤ S) (hrows : Fintype.card I = S^400)
    (hdeg : ∀ i, (B.scope i).card ≤ S^10)
    (hdep : ∀ g, (univ.filter fun i => g ∈ B.scope i).card ≤ S^10)
    (htests : Fintype.card J ≤ S^(2000*S)) :
    ∃ y : G → I → V, ∀ e j,
      |(∑ i, B.value e j i (fun g => y g i)) - ∑ i, mean (B.value e j i)| <
        (Fintype.card I : K) * (1 / (S : K)^120) := by
  let ξ := 1 / (S : K)^120
  have ht : Fintype.card (J × Bool) ≤ 2 * S^(2000*S) := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 htests
  obtain ⟨y,hy⟩ := (B.system ξ).grid hS hrows hdeg hdep ht (B.tests ξ)
  refine ⟨y,fun e j => ?_⟩
  have h : ¬ ∃ j, (Fintype.card I : K) * ξ ≤ B.deviation e j y ∨
      (Fintype.card I : K) * ξ ≤ - B.deviation e j y := of_decide_eq_false (hy e)
  have hj : ¬ ((Fintype.card I : K) * ξ ≤ B.deviation e j y ∨
      (Fintype.card I : K) * ξ ≤ - B.deviation e j y) := fun hc => h ⟨j,hc⟩
  rw [not_or, not_le, not_le] at hj
  rw [abs_lt]
  simp only [deviation, centered, sum_sub_distrib, ξ] at hj
  exact ⟨neg_lt.mp hj.2, hj.1⟩

end Rows

end DSA.Reserve.Fixing
