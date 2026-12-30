/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinAverage
public import DSA.JoinNeighbours

@[expose] public section

/-!
# Sharp cost of an even grid for one queue

For arbitrarily large integral peak K the original optimum is K.
Restrict just the joined pairs to even integral bottoms and minimize
over arbitrary real addresses of all other requests. The resulting
minimum K+E has E² of order K log₂(2K), with explicit constants.
-/

namespace DSA.Join.Phases
open Finset
open scoped Classical

namespace Schedule

variable {α : Type} [Fintype α] {m R H : ℕ} {T : Schedule α m R} {z : T.Padded → ℕ}

theorem Grid.realize (h : T.Grid z H) : T.EvenPlacement H := by
  have step (i : T.Padded) (k : ℕ) (hk : z i + T.height i ≤ k) :
      (z i : ℝ) + T.joined.height i ≤ k := by
    change (z i : ℝ) + ((T.height i : ℚ):ℝ) ≤ k
    exact_mod_cast hk
  refine ⟨fun i => (z i:ℝ),⟨Nat.cast_nonneg _,fun _ => Nat.cast_nonneg _,
    fun i => step i _ (h.top i),fun i j he hm => (h.sep i j he hm).imp (step i _) (step j _)⟩,?_⟩
  intro p
  have := h.aligned p
  refine ⟨z (.inr (.inl p))/2,?_⟩
  dsimp only
  exact_mod_cast (show z (.inr (.inl p)) = 2*(z (.inr (.inl p))/2) by omega)

theorem minimum (hu : T.EvenPlacement H) :
    ∃ B : ℕ, B ≤ H ∧ T.EvenPlacement B ∧ ∀ C, T.EvenPlacement C → (B : ℝ) ≤ C := by
  have hh : ∃ k : ℕ, T.EvenPlacement k := ⟨H,hu⟩
  refine ⟨Nat.find hh,Nat.find_min' hh hu,Nat.find_spec hh,fun C hc => ?_⟩
  obtain ⟨z,hz⟩ := hc.floor
  have hn : 0 ≤ C := by obtain ⟨_,hf,_⟩ := hc; exact hf.nonneg
  exact (Nat.cast_le.mpr (Nat.find_min' hh hz.realize)).trans (Nat.floor_le hn)

end Schedule

namespace Blocks

theorem grid_excess {h B : ℕ} (hh : 4 ≤ h) (hb : (table h).EvenPlacement B) :
    (table h).peak < B := by
  have hs : 1024 ≤ size h := Nat.pow_le_pow_right (n := 4) (i := 5) (j := h+1) (by decide) (by omega)
  obtain ⟨z,hz⟩ := hb.floor
  have hu := excess (by decide : 2 ≤ 2) hz.packing
  rw [Nat.floor_natCast] at hu
  have hl := Nat.mul_le_mul_right (size h) (show 1 ≤ h+1 by omega)
  rw [one_mul] at hl
  omega

theorem fixed_grid {h : ℕ} (hh : 4 ≤ h) :
    let T := table h
    h < T.peak ∧ opt (cut T.joined) = T.peak ∧
    ∃ E : ℕ, T.EvenPlacement ((T.peak+E:ℕ):ℝ) ∧
      (∀ C, T.EvenPlacement C → ((T.peak+E:ℕ):ℝ) ≤ C) ∧
      E^2 ≤ 8*T.peak*(2*T.peak).log2 ∧
      T.peak*(2*T.peak).log2 ≤ 6*(384*E)^2 := by
  let T := table h
  obtain ⟨B,hu,hb,hc⟩ := Schedule.minimum (even_grid_upper h)
  have he := grid_excess hh hb
  let E := B - T.peak
  have hB : T.peak+E = B := Nat.add_sub_of_le he.le
  refine ⟨peak_large h,T.split_optimum,E,by rwa [hB],by rwa [hB],?_,?_⟩
  · have hs : E ≤ (h+1)*size h := Nat.sub_le_iff_le_add'.mpr hu
    exact (Nat.pow_le_pow_left hs _).trans (upper_order h)
  · have hd := even_grid_lower hb
    rw [Nat.floor_natCast] at hd
    apply hd.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold E T; omega) _)

end Blocks
end DSA.Join.Phases
