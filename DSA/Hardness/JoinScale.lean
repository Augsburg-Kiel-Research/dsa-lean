/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Combined

@[expose] public section

/-!
# The separating prefix at unit scale two

All the blue separators have height fourteen. Counting their identities
in the explicit alternating placement gives the same number in an
arbitrary packing. The loss of rooms depends only on the height excess
and the number of division rounds.
-/

namespace DSA.Hardness.Joining
open Prefix Finset

structure Family (m ℓ L z : ℕ) : Prop where
  size : 4 ≤ m
  ternary : 2*m-1 = 3^ℓ
  bits : L = Nat.clog 2 m
  start : z = max 1 (Nat.clog 3 L)

def K (m : ℕ) := (2*m-1)*14

def front (ℓ z : ℕ) := Prefix.build ((3^z-1)/2) (ℓ-z) 2 (by decide)

namespace Family

variable {m ℓ L z D : ℕ} (p : Family m ℓ L z)
include p

theorem standard : Prefix.Scale m ℓ L z ((2*m-1)*(840*L)) :=
  ⟨le_trans (by decide) p.size,p.ternary,p.bits,p.start,rfl⟩

theorem pos : 0 < m := lt_of_lt_of_le (by decide) p.size

theorem width : 2*m-1 = Prefix.length ((3^z-1)/2) (ℓ-z) := p.standard.width

theorem peak : K m = capacity ((3^z-1)/2) (ℓ-z) 2 := by rw [K,capacity,← p.width]

omit p in
theorem spec (ℓ z : ℕ) : Spec ((3^z-1)/2) (ℓ-z) 2 (front ℓ z) :=
  specification _ _ _

theorem blue {y : (front ℓ z).J → ℕ} {H : ℕ} (hp : (front ℓ z).P.Packed y H) :
    ((front ℓ z).P.side y false).card = m-1 := by
  let B := front ℓ z
  have sp := spec ℓ z
  have fit := sp.fits
  rw [capacity, ← p.width] at fit
  obtain ⟨e,he⟩ := B.P.addresses (by decide : 0 < 7*2) sp.uniform
    (sp.terminals.trans p.width.symm) sp.grid fit
  exact B.P.blue_count hp e (fun j => (he j).2)

theorem blue_load : (front ℓ z).P.blueLoad = (m-1)*14 := by
  have sp := spec ℓ z
  rw [blueLoad_eq _ sp.uniform,blues_card _ sp.fits,p.blue sp.fits]

variable {I : Type} (S : Prefix I)

theorem full_peak [Fintype I] (hs : S.input.peak = ((m*14 : ℕ) : ℚ)) :
    ((front ℓ z).P.splice S).input.peak = (K m : ℚ) := by
  rw [splice_peak_eq, (spec ℓ z).peak, ← p.peak,p.blue_load,hs,← Nat.cast_add,← Nat.add_mul,
    show m-1 + m = 2*m-1 by have := p.size; omega, K, max_self]

theorem framed (small : 7 * 3^z * D < K m)
    {y : (front ℓ z).J ⊕ I → ℕ} (hp : ((front ℓ z).P.splice S).Packed y (K m+D)) :
    ∃ (s : Spacing.Line ((2*m-1)*14+D) 14) (A : Finset ℕ),
      S.Framed m D 14 s A (y ∘ Sum.inr) ∧ m - A.card ≤ D + 60*((ℓ-z)*D) := by
  have sm : D < 2*3^(ℓ-z) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 7*3^z)
    rw [p.peak,capacity,Prefix.length,p.standard.heads] at small
    exact small.trans_eq (by ring)
  have hu := (spec ℓ z).uniform
  obtain ⟨hl,hr,hc⟩ := ((front ℓ z).P.splice_packed_iff S hu).mp hp
  obtain ⟨A,hA,hsize⟩ := room_count _ _ (by decide : 0 < 2) sm p.peak p.width _ hl
  rw [← Nat.mul_assoc,Nat.mul_comm (ℓ-z),Nat.mul_assoc] at hsize
  exact ⟨(front ℓ z).P.line (by decide : 0 < 7*2) hu hl,A,
    ⟨p.pos,p.blue hl,hA,hr,hc⟩,by omega⟩

/-- The first admissible lengths are 5, 14 and 41. This improves the
uniform deficit estimate for the parity construction. -/
theorem deficit : m ≤ 5*(m/4) := by
  have h := p.ternary
  have hm := p.size
  rcases lt_or_ge ℓ 3 with e | e
  · have t : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
    rcases t with rfl | rfl | rfl <;> norm_num at h <;> omega
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) e
    norm_num at this
    omega

end Family
end DSA.Hardness.Joining
