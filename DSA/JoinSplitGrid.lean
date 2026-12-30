/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinUpperProgram

@[expose] public section

/-!
# A padded sweep for an already integral grid

The capacity search uses the square of the integer peak as an
upper bound on the optimum. The padding depends on any integer
bound on that peak.
-/
namespace DSA.Join.BatchPair.SplitCode
open Batch Machine

variable {n K : ℕ} (X : Instance (Fin n)) {g : ℚ} (hg : 0 < g)

theorem exact_grid {u : Fin n → ℕ}
    (hu : (X.scale g⁻¹ (inv_pos.mpr hg)).Integral u)
    (hk : ⌈(X.scale g⁻¹ (inv_pos.mpr hg)).peak⌉₊ ≤ K) (hp : 0 < K) :
    let w := Code.sweep g (rows X) (Batch.budget K)
    X.Fits (fun i => (Code.read g w i.val : ℝ)) (Code.height g w) ∧
    (Code.height g w:ℝ) = opt X := by
  let Z := X.scale g⁻¹ (inv_pos.mpr hg)
  let k := ⌈Z.peak⌉₊
  obtain ⟨C,x,_,hx,ho⟩ := hu.search (List.nodup_finRange n) (fun _ => List.mem_finRange _)
  have hc : C ≤ k ^ 2 := by
    exact_mod_cast ho _ (Z.feasible_square hu.unit (Nat.le_ceil _))
  have hl (t) : (X.live t).card ≤ 128*K :=
    (Z.card_live_le hu.unit (Nat.le_ceil _) t).trans
      (hk.trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hb : k ≤ 256*K^2 :=
    hk.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
  obtain ⟨ht,hc'⟩ := Code.credit hp hb hc
  have hf : X.Fits (fun i => (Code.slot g (x i) : ℝ)) (Code.slot g C) := by
    simpa [Code.slot,div_eq_mul_inv,mul_comm] using X.unscale_fits (inv_pos.mpr hg) hx
  obtain ⟨hs,he⟩ := Code.sweep_le X hg hl ht hc' hf
  refine ⟨hs,le_antisymm ((Rat.cast_le.mpr he).trans ?_) (opt_le ⟨_,hs⟩)⟩
  have hh := ho _ (opt_feasible Z)
  rw [Code.slot,Rat.cast_mul,Rat.cast_natCast]
  rw [show Z = X.scale g⁻¹ (inv_pos.mpr hg) from rfl,scaled_opt,Rat.cast_inv] at hh
  exact (le_inv_mul_iff₀ (Rat.cast_pos.mpr hg)).mp hh

end DSA.Join.BatchPair.SplitCode
