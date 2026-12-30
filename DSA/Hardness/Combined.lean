/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Regular
public import DSA.Hardness.Scale
public import DSA.Hardness.Embed
public import DSA.Hardness.SpliceLoad
public import DSA.Hardness.FormulaGap

@[expose] public section

/-!
# The combined instance

Only the matching tests depend on the entries of the triples. The
prefix, all separators, and the times at which the two parts meet
are determined by the list length.
-/

namespace DSA.Hardness.Prefix.Scale
open Finset

variable {m ℓ L z K D k q : ℕ} (p : Scale m ℓ L z K)
    {I : Type} (S : Prefix I)

def combined := p.front.P.splice S

theorem packed {y : p.front.J ⊕ I → ℕ} (hp : (p.combined S).Packed y (K+D))
    (small : 7*3^z*D < K) :
    ∃ (s : Spacing.Line ((2*m-1)*(4*(210*L))+D) (4*(210*L))) (A : Finset ℕ),
      S.Framed m D (4*(210*L)) s A (y ∘ Sum.inr) ∧ m ≤ A.card + 2*D := by
  obtain ⟨hl,hr,hc⟩ := (p.front.P.splice_packed_iff S p.uniform).mp hp
  obtain ⟨A,hA,hsize⟩ :=
    basic_rooms _ _ p.pos p.rounds (p.small small) p.cap p.width _ hl
  have he : K = (2*m-1)*(4*(210*L)) := by rw [p.peak]; ring
  have he' : K+D = (2*m-1)*(4*(210*L))+D := congrArg (· + D) he
  rw [he'] at hl hr hA
  rw [show 840*L = 4*(210*L) by omega] at hA
  have := p.pos
  exact ⟨p.front.P.line (by omega) p.uniform hl,A,
    ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) p.size,p.blue_count hl,hA,hr,hc⟩,hsize⟩

theorem place (layout : S.Layout m (4*(210*L))) :
    (p.combined S).input.Feasible K := by
  rw [show 4*(210*L) = 7*(120*L) by omega] at layout
  obtain ⟨y,h⟩ := embed (show 0 < 120*L by have := p.pos; omega) p.width layout
  refine ⟨fun i => (y i : ℝ),?_⟩
  have e := p.cap
  rw [← e] at h
  exact h

variable [Fintype I]

theorem blue_load : p.front.P.blueLoad = (m-1)*(4*(210*L)) := by
  have hp : p.front.P.Packed p.front.y K := by
    have h := p.spec.fits
    rw [← p.cap] at h
    exact h
  rw [p.front.P.blueLoad_eq p.uniform, p.front.P.blues_card hp, p.blue_count hp]

theorem full_peak (hs : S.input.peak = ((m*(4*(210*L)) : ℕ) : ℚ)) :
    (p.combined S).input.peak = (K : ℚ) := by
  rw [combined,splice_peak_eq, p.spec.peak, ← p.cap,p.blue_load,hs,
    ← Nat.cast_add,← Nat.add_mul, show m-1 + m = 2*m-1 by have := p.size; omega]
  rw [show (2*m-1)*(4*(210*L)) = K by rw [p.peak];ring, max_self]

variable {S} {v W : Fin 3 → Fin m → Fin q}

theorem small_matching (c : S.Checks m (210*L) k) (hk : k ≤ 64*L) (read : c.Reads v)
    (small : 7*3^z*D < K) {y : p.front.J ⊕ I → ℕ} (hp : (p.combined S).Packed y (K+D)) :
    ∃ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) ∧ q ≤ M.card + 9*D := by
  obtain ⟨s,A,h,hR⟩ := p.packed S hp small
  exact h.matching c read p.pos hk rfl hR

end DSA.Hardness.Prefix.Scale
