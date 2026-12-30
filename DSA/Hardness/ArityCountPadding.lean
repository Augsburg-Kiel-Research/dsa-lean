/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityCountScale
public import DSA.Hardness.ThreePaddingRepeat

@[expose] public section

/-!
# Padding to a grid with a fixed number of rounds

Choose the smallest odd side of length at least seven meeting the row
target. The smallest possible grid already supplies a uniform bound
on the ratio of padded rows to original clauses, for every round count.
-/

namespace DSA.Hardness.Triples.ArityPadding
open Finset

def eligible (t M r : ℕ) : Prop := 7 ≤ r ∧ r%2 = 1 ∧ 21*M ≤ r^2*(r^t+1)

instance (t M r : ℕ) : Decidable (eligible t M r) := by
  unfold eligible
  infer_instance

theorem exists_side (t M : ℕ) : ∃ r, eligible t M r := by
  let r := 42*M+7
  refine ⟨r,by unfold r; omega, by unfold r; omega, ?_⟩
  have large : 21*M ≤ r := by unfold r; omega
  rw [sq]
  exact (large.trans (Nat.le_mul_of_pos_right _ (by unfold r; omega))).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

def side (t M : ℕ) := Nat.find (exists_side t M)
def extra (t M : ℕ) := (side t M)^2*((side t M)^t+1) - 21*M
abbrev rows (t M : ℕ) := 21*M + extra t M
def bits (t M : ℕ) := Nat.clog 2 (rows t M)
def peak (t M : ℕ) := 4*(2*(side t M)^2)*(420*bits t M*(side t M)^t)
def factor (t : ℕ) := 49*(7^t+1)

variable {M V b t : ℕ} {β : ℝ} {F : Formula M V}

theorem side_spec (t M : ℕ) : eligible t M (side t M) := Nat.find_spec (exists_side t M)

theorem side_min {r : ℕ} (h : eligible t M r) : side t M ≤ r :=
  Nat.find_min' (exists_side t M) h

theorem rows_eq (t M : ℕ) : rows t M = (side t M)^2*((side t M)^t+1) :=
  Nat.add_sub_of_le (side_spec t M).2.2

theorem scale (t M : ℕ) : Arity.Scale (rows t M) (side t M) t (bits t M) :=
  ⟨(side_spec t M).1, (side_spec t M).2.1, rows_eq t M, rfl⟩

theorem factor_pos (t : ℕ) : 0 < factor t := Nat.mul_pos (by decide) (Nat.succ_pos _)

theorem size (t M : ℕ) : 6*M+extra t M ≤ rows t M := by unfold rows; omega

private theorem factor_bound (t : ℕ) : 84*2^t ≤ factor t := by
  have le : 2*2^t ≤ 7^t+1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ, pow_succ]
      have := Nat.pow_pos (n := t) (by decide : 0 < 7)
      omega
  unfold factor
  omega

theorem side_power (t M : ℕ) :
    (side t M)^(t+2) ≤ rows t M ∧ rows t M ≤ 2*(side t M)^(t+2) := by
  rw [rows_eq, pow_add, Nat.mul_comm (_^t), Nat.mul_add, Nat.mul_one]
  have := Nat.le_mul_of_pos_right ((side t M)^2) (Nat.pow_pos (scale t M).pos (n := t))
  omega

theorem row_bounds (t : ℕ) (hM : 0 < M) :
    21*M ≤ rows t M ∧ rows t M ≤ factor t*M := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  let r := side t M
  have hr : 7 ≤ r ∧ r%2 = 1 := (scale t M).hr
  by_cases he : r = 7
  · rw [rows_eq,show side t M = 7 from he]
    exact Nat.le_mul_of_pos_right (factor t) hM
  have low : 9 ≤ r := by omega
  have prev : (r-2)^2*((r-2)^t+1) < 21*M := by
    by_contra! h
    have := side_min (t := t) (M := M) (r := r-2) ⟨by omega,by omega,h⟩
    change r ≤ r-2 at this
    omega
  have s : r^2 ≤ 2*(r-2)^2 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le low
    rw [hk, show 9+k-2 = 7+k by omega]
    nlinarith
  have u : r^t ≤ 2^t*(r-2)^t :=
    (Nat.pow_le_pow_left (by omega : r ≤ 2*(r-2)) t).trans_eq (mul_pow _ _ _)
  calc
    _ ≤ 2*r^(t+2) := (side_power t M).2
    _ = 2*(r^2*r^t) := by rw [pow_add,Nat.mul_comm (r^t)]
    _ ≤ 2*(2*(r-2)^2*(2^t*(r-2)^t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul s u)
    _ = (4*2^t)*((r-2)^2*(r-2)^t) := by ring
    _ ≤ (4*2^t)*(21*M) :=
      Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans prev.le)
    _ = 84*2^t*M := by ring
    _ ≤ factor t*M := Nat.mul_le_mul_right _ (factor_bound t)

theorem source (t : ℕ) (F : Formula M V) (hb : F.Bounded b) :
    Source F b (values (extra t M) F) (witnesses (extra t M) F) :=
  canonical_source (extra t M) F hb

theorem lists (t : ℕ) (F : Formula M V) :
    Lists (values (extra t M) F) (witnesses (extra t M) F) :=
  canonical_lists (extra t M) F

theorem perfect (t : ℕ) {a : Fin V → Bool} (ha : F.Satisfies a) :
    ∃ B : Finset (Fin (rows t M)), (∀ g, Set.InjOn (values (extra t M) F g) ↑B) ∧
      B.card = 6*M+extra t M :=
  padded_perfect (extra t M) F ha

theorem deficit (t : ℕ) (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card)
    (B : Finset (Fin (rows t M))) (hi : ∀ g, Set.InjOn (values (extra t M) F g) ↑B) :
    fraction β (factor t) b * rows t M ≤ ((6*M+extra t M - B.card : ℕ) : ℝ) :=
  (source t F hb).deficit (factor_pos t) (row_bounds t hM).2 hβ bad B hi

/-- The factor is uniform in the size of the original formula. -/
noncomputable def repeats (t : ℕ) (β : ℝ) (b : ℕ) : ℕ :=
  let k := Nat.sqrt (⌈300*240^t / fraction β (factor t) b⌉₊ - 1)
  k^2*(k^t+1)/21 + 1

theorem repeats_pos (t : ℕ) (β : ℝ) (b : ℕ) : 0 < repeats t β b := Nat.succ_pos _

theorem repeats_large (t : ℕ) (hM : 0 < M) (hβ : 0 < β) (b : ℕ) :
    300*240^t ≤ fraction β (factor t) b * (side t (repeats t β b * M) : ℝ)^2 := by
  let k := Nat.sqrt (⌈300*240^t / fraction β (factor t) b⌉₊ - 1)
  have lower : k < side t (repeats t β b * M) := by
    by_contra! h
    have le := (side_spec t (repeats t β b * M)).2.2.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left h 2) (Nat.add_le_add_right (Nat.pow_le_pow_left h t) 1))
    have := (Nat.mul_le_mul_left 21 (Nat.le_mul_of_pos_right (repeats t β b) hM)).trans le
    change 21*(k^2*(k^t+1)/21+1) ≤ k^2*(k^t+1) at this
    omega
  have hg := fraction_pos hβ (factor_pos t) b
  have h := Nat.sqrt_lt'.mp lower
  rw [mul_comm (fraction _ _ _),← div_le_iff₀ hg,← Nat.cast_pow]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))

theorem repeated_deficit (t : ℕ) (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (bad : ∀ a, β*M ≤ (F.violated a).card) :
    let n := repeats t β b
    ∀ B : Finset (Fin (rows t (n*M))),
      (∀ g, Set.InjOn (values (extra t (n*M)) (F.replicate n) g) ↑B) →
        fraction β (factor t) b * rows t (n*M) ≤ ((6*(n*M)+extra t (n*M) - B.card : ℕ) : ℝ) :=
  deficit t (Nat.mul_pos (repeats_pos t β b) hM) (Formula.replicate_bounded hb _)
    hβ (Formula.replicate_bad bad _)

end DSA.Hardness.Triples.ArityPadding
