/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Heights
public import DSA.Hardness.TwoBisectLayout
public import DSA.Hardness.TwoSeat
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
## A peak packing from a double cover

Every room of width fourteen is divided into two equal parts. Each
part receives the placement for one labeled copy of a triple, scaled
down by a factor of two. The original prefix remains in place.
-/

namespace DSA.Hardness

namespace Prefix
variable {J I : Type} [Fintype J] (P : Prefix J) (S : Prefix I) {m w : ℕ}

theorem bisect_grid {y : J → ℕ} (hu : P.Uniform w) (hg : P.Grid w y)
    (hp : P.Packed y ((2*m-1)*w)) (L : S.twins.Layout m (2*w)) :
    (P.bisect S).Feasible (((2*m-1)*w : ℕ) : ℝ) := by
  have full := P.doubled_packed hp
  have h : 2*((2*m-1)*w) = (2*m-1)*(2*w) := by ring
  rw [h] at full
  have both := L.embed_grid (P.doubled_uniform hu) (P.doubled_grid hg) full
  rw [← h] at both
  exact P.bisect_of_doubled S both

end Prefix

namespace Two

variable {m q L : ℕ} {v W : Fin 3 → Fin m → Fin q}

theorem prefix_min (hh d : ℕ) (j : (Prefix.build hh d 2 (by decide)).J) :
    6 ≤ (Prefix.build hh d 2 (by decide)).P.height j :=
  Prefix.build_min hh d (by decide : 0 < 2) j

theorem bisect_layout (p : Plan v W 2) (hm : 0 < m) :
    let C := compile (steps (program v W L)) q 3 hm (by decide)
    Nonempty (C.tape.twins.Layout m 28) := by
  intro C
  let e : Fin (m*2) ≃ Index m 2 := finProdFinEquiv.symm
  obtain ⟨lay⟩ := program_layout_copies p L hm (by decide : 3 ≤ 3) e
  exact ⟨C.twinLayout e lay⟩

theorem bisect_feasible (p : Plan v W 2) (hm : 0 < m) (hh d : ℕ)
    (hw : 2*m-1 = Prefix.length hh d) :
    let B := Prefix.build hh d 2 (by decide)
    let C := compile (steps (program v W L)) q 3 hm (by decide)
    (B.P.bisect C.tape).Feasible (((2*m-1)*14 : ℕ) : ℝ) := by
  intro B C
  obtain ⟨lay⟩ := bisect_layout (L:=L) p hm
  have spec : Prefix.Spec hh d 2 B := Prefix.specification _ _ _
  have fit : B.P.Packed B.y (Prefix.capacity hh d 2) := spec.fits
  rw [Prefix.capacity, ← hw] at fit
  exact B.P.bisect_grid C.tape spec.uniform spec.grid fit lay

/-- The placement is optimal already because the prefix is full at
the initial slot. No additional condition on the coordinate lists is
needed for this conclusion. -/
theorem bisect_optimal (p : Plan v W 2) (hm : 0 < m) (hh d : ℕ)
    (hw : 2*m-1 = Prefix.length hh d) :
    let B := Prefix.build hh d 2 (by decide)
    let C := compile (steps (program v W L)) q 3 hm (by decide)
    ∃ y, (B.P.bisect C.tape).Optimal y (((2*m-1)*14 : ℕ) : ℝ) := by
  intro B C
  obtain ⟨y,fit⟩ := bisect_feasible (L:=L) p hm hh d hw
  refine ⟨y,fit,?_⟩
  rintro T ⟨_,h⟩
  have spec : Prefix.Spec hh d 2 B := Prefix.specification _ _ _
  have load : (B.P.bisect C.tape).load ((0 : ℕ) : ℚ) = (((2*m-1)*14 : ℕ) : ℚ) := by
    rw [B.P.bisect_load, B.P.splice_left_load _ (Nat.zero_le _), spec.full 0 (Nat.zero_le _),
      Prefix.capacity, ← hw]
  have low := (B.P.bisect C.tape).load_le_peak ((0 : ℕ) : ℚ)
  rw [load] at low
  exact (by exact_mod_cast low :
    (((2*m-1)*14 : ℕ) : ℝ) ≤ ((B.P.bisect C.tape).peak : ℝ)).trans h.peak_le

end Two
end DSA.Hardness
