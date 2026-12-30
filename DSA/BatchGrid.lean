/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Scale
public import DSA.SweepRecover

@[expose] public section

/-!
# A coarse integer grid for objects of height at least u

The grid depends only on the two parameters a and u. Its exact search
uses the object count at a cut before rounding heights.
-/
namespace DSA.Batch
open Finset

variable {ι : Type} (Y : Instance ι) (g : ℚ)

def units (i : ι) := ⌈Y.height i / g⌉₊

def grid (hg : 0 < g) :=
  Y.resize (fun i => (units Y g i:ℚ))
    fun i => Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos (Y.pos i) hg))

variable {g} (hg : 0 < g)

theorem integral : (grid Y g hg).Integral (units Y g) := fun _ => rfl

theorem increase (a : ℚ) (_ha : 0 < a) (hm : ∀ i, g ≤ a*Y.height i) (i : ι) :
    (grid Y g hg).height i ≤ (1+a)/g * Y.height i := by
  change (↑⌈Y.height i / g⌉₊:ℚ) ≤ _
  apply (Nat.ceil_lt_add_one (div_nonneg (Y.pos i).le hg.le)).le.trans
  field_simp
  linarith [hm i]

theorem back : Sweep.Expansion Y (grid Y g hg) g id (fun _ => 0) := by
  refine ⟨hg.le,fun _ _ h => h,fun i => ⟨le_rfl,?_⟩,fun _ _ hn _ he => (hn he).elim⟩
  rw [zero_add,mul_comm]
  exact (div_le_iff₀ hg).mp (Nat.le_ceil (Y.height i / g))

variable [Fintype ι]

theorem live_limit (u : ℚ) (hu : 0 < u) (hm : ∀ i, u ≤ Y.height i)
    (h : Y.peak ≤ 2) {k : ℕ} (hk : 2 ≤ k*u) (t : ℚ) : (Y.live t).card ≤ k := by
  have he : ((Y.live t).card:ℚ)*u ≤ (k:ℚ)*u := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun i _ => hm i)).trans ((Y.load_le_peak t).trans (h.trans hk))
  exact_mod_cast (le_of_mul_le_mul_right he hu)

theorem grid_limit (a : ℚ) (ha : 0 < a) (hm : ∀ i, g ≤ a*Y.height i)
    (h : Y.peak ≤ 2) {k : ℕ} (hk : (1+a)/g * 2 ≤ k) :
    ⌈(grid Y g hg).peak⌉₊ ≤ k := by
  apply Nat.ceil_le.mpr
  apply Instance.peak_le
  intro t
  apply le_trans _ ((mul_le_mul_of_nonneg_left ((Y.load_le_peak t).trans h)
    (show 0 ≤ (1+a)/g by positivity)).trans hk)
  rw [Instance.load,Instance.load,mul_sum]
  exact sum_le_sum (fun i _ => increase Y hg a ha hm i)

variable [DecidableEq ι]

def solve (ids : List ι) : Option (ℚ × (ι → ℚ)) :=
  ((grid Y g hg).exactSearch (units Y g) ids).map fun p =>
    (g*p.1,fun i => g*p.2 i)

theorem solve_spec (a : ℚ) (ha : 0 < a) (hm : ∀ i, g ≤ a*Y.height i)
    {ids : List ι} (hn : ids.Nodup) (hc : ∀ i, i ∈ ids) :
    ∃ C x, solve Y hg ids = some (C,x) ∧ Y.Fits (fun i => (x i:ℝ)) C ∧
      ∀ T, Y.Feasible T → (C:ℝ) ≤ (1+a)*T := by
  obtain ⟨C,x,he,hx,best⟩ := (integral Y hg).search hn hc
  unfold solve
  rw [he]
  refine ⟨_,_,rfl,?_,?_⟩
  · have hf := (back Y hg).restore (H := C) (y := fun i => x i) (by simpa using hx)
    simpa [Sweep.expand] using hf
  · rintro T ⟨z,hz⟩
    have hu : 0 < (g:ℝ) := by exact_mod_cast hg
    have ht := best _ ⟨_, hz.dilate (c := (1+(a:ℝ))/g) (Y := grid Y g hg)
      (by exact_mod_cast (show 0 ≤ (1+a)/g by positivity))
      (fun _ _ h => h) (fun i => by exact_mod_cast increase Y hg a ha hm i)⟩
    rw [Rat.cast_mul,Rat.cast_natCast]
    apply (mul_le_mul_of_nonneg_left ht hu.le).trans
    change _ ≤ (1+(a:ℝ))*T
    rw [← mul_assoc,mul_div_cancel₀ _ hu.ne']

end DSA.Batch
