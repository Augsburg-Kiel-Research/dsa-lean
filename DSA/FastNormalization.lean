/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ContactTheorem
public import DSA.QueueReduction

@[expose] public section

/-!
# Normalize the actual peak of the queue instance

Only the labels that occur are counted.
-/
namespace DSA.Batch
open Finset

variable {ι κ : Type} [Fintype ι] [Nonempty ι] (Z : Instance ι)

def normalize := Z.scale Z.peak⁻¹ (inv_pos.mpr Z.peak_pos)

theorem normalized : (normalize Z).peak = 1 := by
  rw [normalize,Instance.scale_peak,inv_mul_cancel₀ Z.peak_pos.ne']

theorem recover_normalized {y : ι → ℚ} {H α : ℝ}
    (hy : (normalize Z).Approx α (fun i => (y i:ℝ)) H) :
    Z.Approx α (fun i => ((Z.peak*y i:ℚ):ℝ)) ((Z.peak:ℝ)*H) := by
  have hp := Rat.cast_pos (K := ℝ) |>.mpr Z.peak_pos
  constructor
  · have hh := Z.unscale_fits (inv_pos.mpr Z.peak_pos) hy.1
    simpa [div_eq_mul_inv,mul_comm] using hh
  · rintro T ⟨x,hx⟩
    have hh := hy.2 _ ⟨_,Z.scale_fits (inv_pos.mpr Z.peak_pos) hx⟩
    apply (mul_le_mul_of_nonneg_left hh hp.le).trans
    rw [Rat.cast_inv,mul_left_comm _ α, mul_inv_cancel_left₀ hp.ne']

variable [DecidableEq κ] (tag : ι → κ)

abbrev Keys := ↥(univ.image tag)

def key (i : ι) : Keys tag := ⟨tag i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem normalized_queues (ht : Queue.Compatible Z tag) :
    Queue.Compatible (normalize Z) (key tag) := by
  intro i j h
  obtain ⟨he,hc⟩ := ht i j (congrArg Subtype.val h)
  exact ⟨congrArg (Z.peak⁻¹ * ·) he,hc⟩

variable [DecidableEq ι] {p : Params}

def grouped (ht : Queue.Compatible Z tag) (hb : (univ.image tag).card ≤ p.Q)
    (xs : List ι) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) :
    Queues (normalize Z) p (Keys tag) :=
  Queues.make (key tag) (compatible_of_all (normalized_queues Z tag ht))
    (by simpa [Keys] using hb) xs hn hc

end DSA.Batch
