/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.BisectFormulaPath
public import DSA.Hardness.HeightsReduction
public import DSA.Hardness.BasicFill
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
## Double covers give placements in half-unit cells

Number the two copies of rank i by 2i and 2i+1, so that the class
threshold doubles. The placements of two labeled copies of a room
give one placement of twice the width. The prefix is retained and
its addresses are measured in half-units as well.
-/

namespace DSA.Hardness

namespace Tests

variable {m q U : ℕ} {v W : Fin 3 → Fin m → Fin q}

theorem twin_layout (p : Plan v W 2) (L : ℕ) (hm : 0 < m) (hu : 6 ≤ U) :
    Nonempty ((compile (program v W L) q U hm hu).tape.twins.Layout m (2*(4*U))) := by
  let e : Fin (m*2) ≃ Fin m × Fin 2 := finProdFinEquiv.symm
  have cls (i : Fin (m*2)) : i.val < 2*q ↔ (Copies.rank e i).val < q := by
    obtain ⟨⟨j,k⟩,rfl⟩ := e.symm.surjective i
    rw [Copies.rank,e.apply_symm_apply]
    change k.val+2*j.val < 2*q ↔ j.val < q
    omega
  obtain ⟨lay⟩ := Copies.layout p e cls L hm (by omega) hu
  exact ⟨Calendar.twinLayout _ e lay⟩

end Tests

namespace Prefix.Scale

variable {m q ℓ L z K : ℕ} (p : Scale m ℓ L z K) {v W : Fin 3 → Fin m → Fin q}

theorem duplicates (plan : Plan v W 2) :
    ∃ y, (p.front.P.doubled.splice (p.tests v W).tape.twins).Packed y (2*K) := by
  obtain ⟨lay⟩ := Tests.twin_layout plan L p.rows_pos p.large
  have ht : 4*(210*L) = 7*(120*L) := by omega
  rw [ht] at lay
  have fit := p.front.P.doubled_packed p.spec.fits
  have he : 2*K = (2*m-1)*(2*(7*(120*L))) := by rw [p.peak]; ring
  rw [← p.cap, he] at fit
  rw [he]
  exact ⟨_,lay.embed_grid (p.front.P.doubled_uniform p.spec.uniform)
    (p.front.P.doubled_grid p.spec.grid) fit⟩

theorem prefix_above (i : p.front.J) : 210*L+1 < p.front.P.height i := by
  have := p.pos
  have := p.front_min i
  omega

theorem tests_below (i : (p.tests v W).Job) :
    (p.tests v W).tape.height i ≤ 210*L+1 :=
  (Tests.compile_bounds _ _ _ _ _ i).2

end Prefix.Scale
end DSA.Hardness
