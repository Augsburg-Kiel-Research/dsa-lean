/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.JoinScale
public import DSA.Hardness.TwoFramed
public import DSA.Hardness.Parity
public import DSA.Hardness.Routing

@[expose] public section

/-!
# An unconditional family of unsplit instances

The two-height suffix is attached to the scale-two prefix with no
filler requests. Even if real addresses are allowed, every packing
exceeds the peak by a fixed fraction of the peak divided by L.
-/

namespace DSA.Hardness.Joining
open Finset Prefix

variable {m q ℓ L z D : ℕ} {v W : Fin 3 → Fin m → Fin q}

def suffix (v W : Fin 3 → Fin m → Fin q) (L : ℕ) (hm : 0 < m) :=
  Two.compile (Two.steps (Two.program v W L)) q 3 hm (by decide)

namespace Family

variable (p : Family m ℓ L z)

def unsplit (v W : Fin 3 → Fin m → Fin q) :=
  (front ℓ z).P.splice (suffix v W L p.pos).tape

theorem unsplit_peak (hw : Lists v W) :
    (p.unsplit v W).input.peak = (K m : ℚ) :=
  p.full_peak _ (Two.program_peak hw L p.pos (by decide : 3 ≤ 3))

theorem unsplit_loss (hq : q ≤ m) (hw : Lists v W)
    (bad : ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m/4 ≤ q)
    {y} (hp : (p.unsplit v W).Packed y (K m + D)) :
    K m ≤ 14280*(L*D) := by
  by_cases sm : 7*3^z*D < K m
  · have hL : m ≤ 2^L := by rw [p.bits]; exact Nat.le_pow_clog (by decide) _
    obtain ⟨s,A,fit,hR⟩ := p.framed (suffix v W L p.pos).tape sm hp
    obtain ⟨M,hi,miss⟩ := Two.framed_matching hq hL hw p.pos (by decide : 3 ≤ 3) fit
    have low := bad M hi
    have start := p.start
    have lev := p.standard.levels
    have hd := Nat.mul_le_mul_right D (show ℓ-z+1 ≤ L by omega)
    rw [Nat.add_mul,one_mul] at hd
    rw [Nat.add_mul,Nat.mul_assoc] at miss
    have := p.deficit
    unfold K
    omega
  · have hr := Nat.mul_le_mul_right D p.standard.levels.2.2
    rw [Nat.mul_assoc] at sm hr
    omega

theorem unsplit_gap (hq : q ≤ m) (hw : Lists v W)
    (bad : ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m/4 ≤ q)
    {H : ℝ} (hf : (p.unsplit v W).input.Feasible H) :
    (1+1/(14280*(L : ℝ)))*K m ≤ H := by
  classical
  obtain ⟨y,hy⟩ := hf
  have hp := hy.peak_le
  rw [p.unsplit_peak hw] at hp
  have lo : (K m : ℝ) ≤ H := by exact_mod_cast hp
  have hfloor : K m ≤ ⌊H⌋₊ := Nat.le_floor lo
  let D := ⌊H⌋₊ - K m
  have he : K m + D = ⌊H⌋₊ := Nat.add_sub_of_le hfloor
  have hf' : (p.unsplit v W).Packed (fun j => ⌊y j⌋₊) (K m+D) := by
    rw [he]
    have hi := (p.unsplit v W).integral
    exact hi.fits (ids := Finset.univ.toList) (by simp) (hi.floor hy _)
  have excess := p.unsplit_loss hq hw bad hf'
  have := p.standard.pos
  refine le_trans ?_ (Nat.floor_le (show 0 ≤ H from (Nat.cast_nonneg _).trans lo))
  rw [← he,Nat.cast_add,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  gcongr
  rw [div_le_iff₀ (by positivity),mul_comm (D : ℝ),mul_assoc]
  exact_mod_cast excess

end Family
end DSA.Hardness.Joining
