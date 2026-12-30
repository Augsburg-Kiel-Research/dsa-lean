/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.ThreeOutput

@[expose] public section

/-!
# The square-root gap with exactly three heights

A fixed number of copies deals with small inputs. This number depends
only on the two constants of the source promise. The output itself
takes a natural repetition count and does not use a truth assignment.
-/

namespace DSA.Hardness.Triples.ThreePadding

variable {M V b n : ℕ} {F : Formula M V} {β : ℝ}

set_option maxHeartbeats 600000 in
/-- The whole reduction under the gap promise. The size, the three heights
and the peak are independent of which side of the promise holds. -/
theorem three_heights_at (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hn : 0 < n) (big : 2*1976 ≤ fraction β 32 b * rows (n*M)) :
    let P := output (F.replicate n) (Nat.mul_pos hn hM)
    let K := peak (n*M)
    P.heights = {5,6,32} ∧ P.input.peak = K ∧ K ≤ 1024*n*M ∧
    ((∃ a, F.Satisfies a) → ∃ y, P.Packed y K) ∧
    ((∀ a, β*M ≤ (F.violated a).card) → ∀ H, P.input.Feasible H →
      K+fraction β 32 b/2392 * Real.sqrt K ≤ H) :=
  ⟨heights (F.replicate n) (Nat.mul_pos hn hM),
    output_peak (F.replicate n) (Nat.mul_pos hn hM),
    (peak_bounds (Nat.mul_pos hn hM)).2.trans_eq (Nat.mul_assoc 1024 n M).symm,
    fun ⟨a,ha⟩ => yes (F := F.replicate n) (Nat.mul_pos hn hM)
      (Formula.replicate_yes (F := F) (a := a) ha n),
    fun bad _ hf => gap_large (F := F.replicate n) (Nat.mul_pos hn hM)
      (Formula.replicate_bounded (F := F) hb n) hβ
      (Formula.replicate_bad (F := F) bad n) big hf⟩

theorem three_heights (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β) :
    let n := repeats β b
    let P := output (F.replicate n) (Nat.mul_pos (repeats_pos hβ b) hM)
    let K := peak (n*M)
    P.heights = {5,6,32} ∧ P.input.peak = K ∧ K ≤ 1024*n*M ∧
    ((∃ a, F.Satisfies a) → ∃ y, P.Packed y K) ∧
    ((∀ a, β*M ≤ (F.violated a).card) → ∀ H, P.input.Feasible H →
      K+fraction β 32 b/2392 * Real.sqrt K ≤ H) :=
  three_heights_at hM hb hβ (repeats_pos hβ b) (repeats_large hM hβ b)

theorem separation {u K C : ℕ} {γ : ℝ}
    (hu : 0 < u) (peak : K = 64*u^2) (hc : 0 < C) (large : 299*64 < C*γ) :
    (1+1/((C*u : ℕ) : ℝ))*K < K + γ/2392 * Real.sqrt K := by
  have hs : Real.sqrt K = 8*(u : ℝ) := by
    rw [peak]
    push_cast
    rw [show (64:ℝ)*u^2 = (8*(u:ℝ))^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hs,peak]
  push_cast
  have pos : (0 : ℝ) < u := by positivity
  have pos' : (0 : ℝ) < C := by positivity
  rw [add_mul,one_mul]
  apply add_lt_add_right
  field_simp
  nlinarith [mul_lt_mul_of_pos_right large pos]

private theorem result_of_gap {I : Type} (P : Prefix I) (K d : ℕ) {Y : Prop} {g : ℝ}
    (hy : Y → ∃ y, P.Packed y K)
    (hn : ¬Y → ∀ H, P.input.Feasible H → g ≤ H)
    (sep : (1+1/(d : ℝ))*K < g) :
    ∀ y H, P.input.Approx (1+1/(d : ℝ)) y H →
      (H ≤ (1+1/(d : ℝ))*K ↔ Y) := by
  intro y H out
  constructor
  · intro test
    by_contra neg
    exact (not_lt_of_ge (hn neg H ⟨y,out.1⟩)) (test.trans_lt sep)
  · intro pos
    obtain ⟨z,hz⟩ := hy pos
    exact out.2 _ ⟨_,hz⟩

set_option maxHeartbeats 600000 in
theorem decision {C : ℕ} {Y : Prop} (hM : 0 < M) (hb : F.Bounded b) (hβ : 0 < β)
    (hy : Y → ∃ a, F.Satisfies a) (hn : ¬Y → ∀ a, β*M ≤ (F.violated a).card)
    (hc : 0 < C) (large : 299*64 < C*fraction β 32 b) :
    let n := repeats β b
    let P := output (F.replicate n) (Nat.mul_pos (repeats_pos hβ b) hM)
    let K := peak (n*M)
    let d := C*side (n*M)
    0 < d ∧ 64*d^2 = C^2*K ∧
      ∀ y H, P.input.Approx (1+1/(d : ℝ)) y H →
        (H ≤ (1+1/(d : ℝ))*K ↔ Y) := by
  intro n P K d
  have hu := side_pos (Nat.mul_pos (repeats_pos hβ b) hM)
  obtain ⟨_,_,_,yes',no'⟩ := three_heights hM hb hβ
  refine ⟨Nat.mul_pos hc hu,?_,?_⟩
  · unfold d K
    rw [peak_eq]; ring
  · exact result_of_gap P K d (Y := Y) (g := K+fraction β 32 b/2392 * Real.sqrt K) (fun h => yes' (hy h)) (fun h => no' (hn h))
      (separation hu (peak_eq (n*M)) hc large)

end DSA.Hardness.Triples.ThreePadding
