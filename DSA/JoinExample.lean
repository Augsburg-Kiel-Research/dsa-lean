/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinGroups

@[expose] public section

/-!
# A single pair can cost one extra address

Use the order A through I, putting the second copy of A at the end of
the original list. The impossibility proof floors arbitrary real
bottoms and uses only the conflicts of the nine joined requests.
-/

namespace DSA.Join.Example
open Finset

def cell {n : ℕ} (a : List ℕ) (i : Fin n) : ℕ := a[i.val]?.getD 0

def first : Fin 9 → ℕ := cell [0,0,1,1,2,3,5,6,8]
def last : Fin 9 → ℕ := cell [1,2,5,6,6,8,7,9,10]
def height : Fin 9 → ℕ := cell [2,2,1,1,1,1,1,2,2]
def position : Fin 9 → ℕ := cell [3,1,3,0,1,2,3,0,2]
def tag (i : Fin 10) : Fin 9 := ⟨i.val%9, Nat.mod_lt _ (by decide)⟩
def pieces : Fin 10 → ℕ := cell [1,2,1,1,1,1,1,2,2,1]
def locations : Fin 10 → ℕ := cell [0,1,3,0,1,2,3,0,2,3]

def joined : Instance (Fin 9) where
  start i := first i
  stop i := last i
  height i := height i
  valid := by intro i; exact_mod_cast (show ∀ i, first i < last i by decide) i
  pos := by intro i; exact_mod_cast (show ∀ i, 0 < height i by decide) i

def original : Instance (Fin 10) where
  start i := joined.start (tag i)
  stop i := joined.stop (tag i)
  height i := pieces i
  valid i := joined.valid (tag i)
  pos := by intro i; exact_mod_cast (show ∀ i, 0 < pieces i by decide) i

theorem single_join : Formed original joined tag := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun j => ?_⟩
  have he : fiber tag j = univ.filter (fun i => tag i = j) := by ext; simp
  rw [he]
  change (height j : ℚ) = ∑ i ∈ univ.filter (fun i => tag i = j), (pieces i : ℚ)
  exact_mod_cast (show ∀ j, height j = ∑ i ∈ univ.filter (fun i => tag i = j), pieces i by
    decide +kernel) j

theorem old_feasible : original.Feasible 4 := by
  have hi : original.Integral pieces := fun _ => rfl
  have hv : Sweep.Valid original.Meet pieces 4 (List.finRange 10) locations := by
    unfold Sweep.Valid
    decide +kernel
  exact ⟨_,by simpa using hi.fits List.mem_finRange hv⟩

theorem new_feasible : joined.Feasible 5 := by
  have hi : joined.Integral height := fun _ => rfl
  have hv : Sweep.Valid joined.Meet height 5 (List.finRange 9) position := by
    unfold Sweep.Valid
    decide +kernel
  exact ⟨_,by simpa using hi.fits List.mem_finRange hv⟩

theorem four_impossible {z : Fin 9 → ℕ} {H : ℕ}
    (h : Sweep.Valid joined.Meet height H (List.finRange 9) z) (hh : H < 5) : False := by
  have top (i : Fin 9) := h.1 i (List.mem_finRange i)
  have sep (i j : Fin 9) := h.2 i (List.mem_finRange i) j (List.mem_finRange j)
  have t0 : z 0 + 2 ≤ H := top 0
  have t1 : z 1 + 2 ≤ H := top 1
  have p01 : z 0 + 2 ≤ z 1 ∨ z 1 + 2 ≤ z 0 := sep 0 1 (by decide) (by decide)
  have t2 : z 2 + 1 ≤ H := top 2
  have p12 : z 1 + 2 ≤ z 2 ∨ z 2 + 1 ≤ z 1 := sep 1 2 (by decide) (by decide)
  have t3 : z 3 + 1 ≤ H := top 3
  have p13 : z 1 + 2 ≤ z 3 ∨ z 3 + 1 ≤ z 1 := sep 1 3 (by decide) (by decide)
  have p23 : z 2 + 1 ≤ z 3 ∨ z 3 + 1 ≤ z 2 := sep 2 3 (by decide) (by decide)
  have t4 : z 4 + 1 ≤ H := top 4
  have p24 : z 2 + 1 ≤ z 4 ∨ z 4 + 1 ≤ z 2 := sep 2 4 (by decide) (by decide)
  have p34 : z 3 + 1 ≤ z 4 ∨ z 4 + 1 ≤ z 3 := sep 3 4 (by decide) (by decide)
  have t5 : z 5 + 1 ≤ H := top 5
  have p25 : z 2 + 1 ≤ z 5 ∨ z 5 + 1 ≤ z 2 := sep 2 5 (by decide) (by decide)
  have p35 : z 3 + 1 ≤ z 5 ∨ z 5 + 1 ≤ z 3 := sep 3 5 (by decide) (by decide)
  have p45 : z 4 + 1 ≤ z 5 ∨ z 5 + 1 ≤ z 4 := sep 4 5 (by decide) (by decide)
  have t6 : z 6 + 1 ≤ H := top 6
  have p36 : z 3 + 1 ≤ z 6 ∨ z 6 + 1 ≤ z 3 := sep 3 6 (by decide) (by decide)
  have p46 : z 4 + 1 ≤ z 6 ∨ z 6 + 1 ≤ z 4 := sep 4 6 (by decide) (by decide)
  have p56 : z 5 + 1 ≤ z 6 ∨ z 6 + 1 ≤ z 5 := sep 5 6 (by decide) (by decide)
  have t7 : z 7 + 2 ≤ H := top 7
  have p57 : z 5 + 1 ≤ z 7 ∨ z 7 + 2 ≤ z 5 := sep 5 7 (by decide) (by decide)
  have p67 : z 6 + 1 ≤ z 7 ∨ z 7 + 2 ≤ z 6 := sep 6 7 (by decide) (by decide)
  have t8 : z 8 + 2 ≤ H := top 8
  have p78 : z 7 + 2 ≤ z 8 ∨ z 8 + 2 ≤ z 7 := sep 7 8 (by decide) (by decide)
  omega

theorem exact_cost :
    original.peak = 4 ∧ joined.peak = 4 ∧ opt original = 4 ∧ opt joined = 5 := by
  have hp : (4:ℚ) ≤ original.peak := by
    have he : original.load 0 = 4 := by decide +kernel
    exact he.ge.trans (original.load_le_peak _)
  have hp' : (4:ℝ) ≤ original.peak := by exact_mod_cast hp
  have ho : opt original = 4 :=
    le_antisymm (opt_le old_feasible) (hp'.trans (peak_le_opt original))
  have hk : original.peak = 4 := le_antisymm
    (by exact_mod_cast (peak_le_opt original).trans_eq ho) hp
  refine ⟨hk,single_join.peak.trans hk,ho,le_antisymm (opt_le new_feasible) ?_⟩
  obtain ⟨_,hy⟩ := opt_feasible joined
  have hi : joined.Integral height := fun _ => rfl
  have ht := hi.floor hy (List.finRange 9)
  have hz : 5 ≤ ⌊opt joined⌋₊ := le_of_not_gt (four_impossible ht)
  exact_mod_cast (Nat.cast_le (α := ℝ) |>.mpr hz).trans (Nat.floor_le hy.nonneg)

end DSA.Join.Example
