/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMRestoreRun

@[expose] public section

namespace DSA.RAM.Peak.Restore
open Exact Exact.Term Block Machine.SweepTape
open scoped DSA.RAM.Block

open DSA.Reduction

variable {n d D M U : ℕ} {X : Instance (Fin n)} {A : Projection n}
    {y : Fin A.m → ℕ} {C : ℝ} {ε : ℚ}

theorem offset_bound {Z : Instance (Fin n)} (hδ : 0 < ε) (h : PacketSpec Z ε A)
    (i : Fin n) : A.offset i ≤ 4 := by
  let D := Sweep.D (ε/8)
  have hτ : Parameters.tau D ≤ 1/1024 := tau_upper (precision_large hδ)
  have hτ' : 0 < Parameters.tau D := Parameters.tau_pos (precision_large hδ)
  have hh : A.Z.height (A.owner i) ≤ 1+6*Parameters.tau D :=
    (A.Z.height_le_peak _).trans h.peak
  have hj : A.offset i ≤ (1+Parameters.tau D)*A.Z.height (A.owner i) :=
    (le_add_of_nonneg_right (Z.pos i).le).trans (h.expansion.range i).2
  exact hj.trans ((mul_le_mul (show 1+Parameters.tau D ≤ 2 by linarith)
    (show A.Z.height (A.owner i) ≤ 2 by linarith) (A.Z.pos _).le (by norm_num)).trans
      (by norm_num))

theorem multiplier_pos [Nonempty (Fin n)] (X : Instance (Fin n)) (d : ℕ) :
    0 < multiplier X d := Nat.ceil_pos.mpr (Near.compact X d).peak_pos

theorem multiplier_bound (X : Instance (Fin n)) (hd : 0 < d) :
    multiplier X d ≤ 64*n^2*d := by
  have hh := (Near.compact X d).stacking.choose_spec.peak_le.trans (Near.compact_mass X hd)
  apply Nat.ceil_le.mpr
  have hb : ((Near.compact X d).peak:ℝ) ≤ 64*(n:ℝ)^2*d := by nlinarith
  exact_mod_cast hb

theorem solution_bound {Z : Instance (Fin n)} {K : ℕ} {h : Fin n → ℕ}
    {z : Fin n → ℕ} (hi : Z.Integral h) (hk : ⌈Z.peak⌉₊ ≤ K)
    (hz : Z.Optimal (fun i => (z i : ℝ)) C) (i : Fin n) : z i ≤ K^2 := by
  have hf := Z.feasible_square hi.unit (Nat.ceil_le.mp hk)
  have ht : (z i : ℝ) ≤ (K:ℝ)^2 := (le_add_of_nonneg_right (Z.height_pos i).le).trans
    ((hz.1.top i).trans (hz.2 _ hf))
  exact_mod_cast ht

def radius (n D : ℕ) := 2^(n.size+D^6+7)
def budget (n D U : ℕ) := max U ((radius n D)^8)
def width (n D U : ℕ) := U.size + 8*(n.size+D^6+7) + 3

theorem width_bound (n D U : ℕ) : Exact.span (budget n D U) ≤ width n D U := by
  unfold Exact.span budget radius width
  rw [← pow_mul,max_def]
  split
  · rw [Nat.size_pow,mul_comm _ 8]
    omega
  omega

structure Bounds (n d M : ℕ) : Prop where
  big : 64 ≤ M
  jobs : n ≤ M
  degree : Restore.degree d ≤ M
  heights : 64*n^2*d ≤ M^4
  reciprocal : Restore.reciprocal (Restore.degree d) ≤ M
  power : (Restore.reciprocal (Restore.degree d))^40 ≤ M
  divisor : Restore.divisor (Restore.degree d) ≤ M^3
  integer : integerBound (Restore.degree d) ≤ M^3

theorem bounds (n : ℕ) (hd : 0 < d) : Bounds n d (radius n (degree d)) := by
  let D := degree d
  let M := radius n D
  have hD : 1024 ≤ D := large hd
  have hB : 2^(D^6) ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨ht,hq,_,_,_,_,_,ha,_⟩ := Order.scale_bound hD hB
  have hn : n ≤ M := Nat.lt_size_self n |>.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hk : d ≤ D := by
    unfold D degree
    rw [precision_eq]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 32768)
  have hu : 64 ≤ M := by omega
  have hh : D ≤ M := by omega
  refine ⟨hu,hn,hh,?_,hq,ht,?_,?_⟩
  · apply (Nat.mul_le_mul (Nat.mul_le_mul hu (Nat.pow_le_pow_left hn 2))
      (hk.trans hh)).trans_eq
    ring
  · apply (Nat.mul_le_mul (Nat.mul_le_mul hh hq) ht).trans_eq
    ring
  apply (Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ M by omega) hh) ht).trans_eq
  ring

theorem Bounds.short_le (b : Bounds n d M) (X : Instance (Fin n)) (hd : 0 < d) :
    4*(multiplier X d*Restore.divisor (Restore.degree d)) ≤ M^8 := by
  have := b.big
  apply (Nat.mul_le_mul (show 4 ≤ M by omega) (Nat.mul_le_mul
    ((multiplier_bound X hd).trans b.heights) b.divisor)).trans_eq
  ring

theorem Bounds.extend (b : Bounds n d M) {j : ℕ} (hj : j ≤ 8) :
    M^j ≤ max U (M^8) :=
  (Nat.pow_le_pow_right (by have := b.big;omega) hj).trans (le_max_right _ _)

theorem Bounds.within (_b : Bounds n d M) : M ≤ max U (M^8) :=
  (Nat.le_self_pow (by decide) _).trans (le_max_right _ _)

end DSA.RAM.Peak.Restore
