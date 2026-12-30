/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchParameters

@[expose] public section

/-!
# Single-exponential trial count

We sum over all integer capacities. This permits testing them in
increasing order, even when the optimum is zero.
-/
namespace DSA.Batch

theorem states {K d : ℕ} (hk : K ≤ 256*d^2) :
    K^2+1 ≤ 2^(21*(d.log2+1)) := by
  let r := d.log2+1
  have he : K < 2^(10*r) := by
    apply hk.trans_lt
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (show d < 2^r from Nat.lt_log2_self) (by decide : 2 ≠ 0))
      (by decide : 0 < 256))
    rw [← pow_mul,show (256:ℕ) = 2^8 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  apply Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)) ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold r; omega)

def budget (d : ℕ) := 2^(2709*d*(d.log2+1))

theorem trial_bound {K d m : ℕ} (hd : 0 < d) (hk : K ≤ 256*d^2) :
    (K^2+1)*(m*(K^2+1)^(128*d)) ≤ budget d*m := by
  calc
    _ = (K^2+1)^(128*d+1)*m := by rw [pow_succ]; ring
    _ ≤ (2^(21*(d.log2+1)))^(128*d+1)*m := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (states hk) _)
    _ ≤ _ := by
      unfold budget
      rw [← pow_mul]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by decide)
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (by omega)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (p : Params) (Y : Instance ι)

def trials (ids : List ι) :=
  let Z := grid Y p.g p.gp
  Z.allTrials (units Y p.g) (⌈Z.peak⌉₊ ^ 2) ids

theorem trials_le (hm : ∀ i, p.u ≤ Y.height i) (h : Y.peak ≤ 2)
    {ids : List ι} (hn : ids.Nodup) : trials p Y ids ≤ budget p.D * ids.length := by
  let Z := grid Y p.g p.gp
  have hh := grid_limit Y p.gp p.a p.pos (fun i =>
    mul_le_mul_of_nonneg_left (hm i) p.pos.le) h p.height
  have hl : ∀ t, (Z.live t).card ≤ 128*p.D := live_limit Y p.u p.up hm h p.live
  exact (Z.allTrials_le (units Y p.g) _ hn hl).trans (trial_bound p.dp hh)

end DSA.Batch
