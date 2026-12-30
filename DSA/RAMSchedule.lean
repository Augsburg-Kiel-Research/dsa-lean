/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMStageRepair

@[expose] public section

namespace DSA.RAM.Network
variable {α : Type} {v : α → ℚ} {x y z : ℕ → α} {b d k m : ℕ}

variable {n : ℕ}

/-- The outer loop fixes a block size 2*h. The inner loop starts at
stride h and finishes at stride one. Each stage scans all records. -/
inductive Sweep (v : α → ℚ) (n : ℕ) : ℕ → ℕ → (ℕ → α) → (ℕ → α) → Prop where
  | start {d : ℕ} {x y : ℕ → α} (g : Stage v n d d x y) : Sweep v n d 0 x y
  | step {k d : ℕ} {x y z : ℕ → α} (h : Sweep v n (2*d) k x y)
      (g : Stage v n (2^(k+1)*d) d y z) : Sweep v n d (k+1) x z

theorem Sweep.block (h : Sweep v n d k x y) (hd : 0 < d)
    (hb : 2*(2^k*d) ∣ b) (hn : b+2*(2^k*d) ≤ n) : Ladder v b d k x y := by
  induction h with
  | start g =>
    simp only [pow_zero,one_mul] at hb hn
    exact .start (g.pairs hd hb hn)
  | @step k d x y z h g ih =>
    have he : 2^k*(2*d) = 2^(k+1)*d := by ring
    exact .step (ih (by omega) (by rwa [he]) (by rwa [he]))
      (fun r hr => g.repair hd (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)) rfl hb hn hr)

inductive Schedule (v : α → ℚ) (n : ℕ) : ℕ → (ℕ → α) → (ℕ → α) → Prop where
  | start (x : ℕ → α) : Schedule v n 0 x x
  | step {k : ℕ} {x y z : ℕ → α} (h : Schedule v n k x y)
      (g : Sweep v n 1 k y z) : Schedule v n (k+1) x z

theorem Schedule.passes (h : Schedule v n k x y) : Passes v n k x y := by
  induction h with
  | start x => exact .start x
  | @step k x y z h g ih =>
    refine .step ih (fun i hi => g.block (by decide) ?_ ?_)
    · rw [show 2*(2^k*1) = 2^(k+1) by ring]
      exact dvd_mul_left _ _
    · rwa [show i*2^(k+1)+2*(2^k*1) = (i+1)*2^(k+1) by ring]

theorem Schedule.sorted (h : Schedule v (2^k) k x y) :
    ordered v (lane y 0 1 (2^k)) ∧ (lane y 0 1 (2^k)).Perm (lane x 0 1 (2^k)) := by
  simpa only [Ascending,zero_mul] using h.passes.blocks (i := 0) (by simp)

end DSA.RAM.Network
