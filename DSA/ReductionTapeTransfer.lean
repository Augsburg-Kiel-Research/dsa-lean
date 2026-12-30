/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionTapeProjection

/-!
# From any solution of the reduced instance to a packing of the input

The geometric estimate holds for arbitrary real addresses and heights.
For rational addresses the list computation uses exactly the same map.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Machine.SweepTape

variable {ι γ : Type} {A : Instance ι} {B : Instance γ}
    {s : ℚ} {owner : ι → γ} {offset : ι → ℚ}

theorem insert_members (e : Sweep.Expansion A B s owner offset)
    {hs : 0 < s} {y : γ → ℝ} {C : ℝ} (hy : (B.scale s hs).Fits y C) :
    A.Fits (fun i => y (owner i) + offset i) C := by
  have lower (i : ι) : 0 ≤ (offset i : ℝ) := by exact_mod_cast (e.range i).1
  have upper (i : ι) : (offset i : ℝ) + A.height i ≤ (B.scale s hs).height (owner i) := by
    exact_mod_cast (e.range i).2
  have order (i j : ι)
      (h : y (owner i) + (B.scale s hs).height (owner i) ≤ y (owner j)) :
      y (owner i) + offset i + A.height i ≤ y (owner j) + offset j := by
    rw [add_assoc]
    exact (add_le_add_right (upper i) _).trans (h.trans (le_add_of_nonneg_right (lower j)))
  refine ⟨hy.nonneg,fun i => add_nonneg (hy.bottom (owner i)) (lower i),?_,?_⟩
  · intro i
    rw [add_assoc]
    exact (add_le_add_right (upper i) _).trans (hy.top _)
  · intro i j hn hm
    by_cases he : owner i = owner j
    · have h : (offset i : ℝ) + A.height i ≤ offset j ∨
          (offset j : ℝ) + A.height j ≤ offset i := by
        exact_mod_cast e.sep i j hn hm he
      rw [he,add_assoc,add_assoc]
      exact h.imp (add_le_add_right · _) (add_le_add_right · _)
    · obtain ⟨t,hi,hj⟩ := A.meet_iff.mp hm
      exact (hy.sep _ _ he (B.meet_of_active (e.contain _ t hi)
        (e.contain _ t hj))).imp (order i j) (order j i)

variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ} {P : Projection n} {a C : ℝ}

def inPeakUnits (X : Instance (Fin n)) [Nonempty (Fin n)] :=
  X.scale X.peak⁻¹ (inv_pos.mpr X.peak_pos)

theorem normalized_peak (X : Instance (Fin n)) [Nonempty (Fin n)] :
    (inPeakUnits X).peak = 1 := by
  rw [inPeakUnits,X.scale_peak,inv_mul_cancel₀ X.peak_pos.ne']

theorem original_units [Nonempty (Fin n)] {y : Fin n → ℝ} (h : (inPeakUnits X).Approx a y C) :
    X.Approx a (fun i => (X.peak:ℝ) * y i) (X.peak*C) := by
  have hp : (0 : ℝ) < X.peak := by exact_mod_cast X.peak_pos
  refine ⟨?_,?_⟩
  · simpa only [Rat.cast_inv,div_inv_eq_mul,mul_comm _ (X.peak:ℝ)] using
      X.unscale_fits (inv_pos.mpr X.peak_pos) h.1
  · rintro H ⟨z,hz⟩
    have hh := h.2 _ ⟨_,X.scale_fits (inv_pos.mpr X.peak_pos) hz⟩
    rw [Rat.cast_inv] at hh
    apply (mul_le_mul_of_nonneg_left hh hp.le).trans_eq
    field_simp

def realExpansion (P : Projection n) (D : ℕ) (y : Fin P.m → ℝ) (i : Fin n) :=
  (recoverFactor D : ℝ) * y (P.owner i) + P.offset i

theorem PacketSpec.transfer (h : PacketSpec X ε P) (hε : 0 < ε) (ha : 0 ≤ a)
    {y : Fin P.m → ℝ}
    (hy : ((grid (Sweep.D (ε/8)) (precision_large hε)).rounded P.Z).Approx a y C) :
    X.Approx (a*(1+ε)) (realExpansion P (Sweep.D (ε/8)) y)
      (recoverFactor (Sweep.D (ε/8)) * C) := by
  refine ⟨insert_members h.expansion (nominal_space (precision_large hε) h.minimum h.peak hy.1),?_⟩
  intro H hf
  have hh : 0 ≤ H := by obtain ⟨_,hz⟩ := hf; exact hz.nonneg
  exact recovery_bound hε h.minimum h.peak ha hh hy (h.comparison _ hf)

def rationalExpansion (s : ℚ) (P : Projection n) (D : ℕ) (y : Fin P.m → ℚ) :=
  Sweep.expand (s*(1+tau D)) P.owner (fun i => s*P.offset i)
    (fun j => tiny D / D * y j)

theorem expansion_cast (s : ℚ) (P : Projection n) (D : ℕ) (y : Fin P.m → ℚ) :
    (fun i => (rationalExpansion s P D y i : ℝ)) =
      (fun i => (s:ℝ) * realExpansion P D (fun j => (y j : ℝ)) i) := by
  funext i
  simp only [rationalExpansion,Sweep.expand,realExpansion,recoverFactor,Rat.cast_add,Rat.cast_mul]
  ring

theorem solution [Nonempty (Fin n)] (h : PacketSpec (inPeakUnits X) ε P) (hε : 0 < ε)
    (ha : 0 ≤ a) {y : Fin P.m → ℚ}
    (hy : ((grid (Sweep.D (ε/8)) (precision_large hε)).rounded P.Z).Approx a
      (fun i => (y i : ℝ)) C) :
    X.Approx (a*(1+ε)) (fun i => (rationalExpansion X.peak P (Sweep.D (ε/8)) y i : ℝ))
      (X.peak * ((recoverFactor (Sweep.D (ε/8)):ℝ) * C)) := by
  rw [expansion_cast]
  exact original_units (h.transfer hε ha hy)

end DSA.Reduction
