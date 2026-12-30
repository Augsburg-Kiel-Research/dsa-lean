/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRoundCost
public import DSA.RAMExponent

@[expose] public section

namespace DSA.RAM.Round

open Machine Machine.Boxing Box.Sharp

variable {n d : ℕ} (X : Instance (Fin n))

def length (i : Fin n) := bits (X.height i).num + bits (X.height i).den
def volume := ∑ i, length X i
def power (d : ℕ) := Near.exponent (tallest (rows X)) n d
def width (d : ℕ) := (volume X + 32*n*d + Near.precision n d).size + 1
def runHeight (d : ℕ) (i : Fin n) :=
  runFor program #[(X.height i).num,(X.height i).den,power X d] 15

theorem greatest (i : Fin n) : ∃ j, tallest (rows X) = X.height j := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ X.height ⟨i,Finset.mem_univ _⟩
  exact ⟨j,le_antisymm (tallest_le X (X.pos j).le (fun k => hj k (Finset.mem_univ _))) (height_le_tallest X j)⟩

theorem power_width (i : Fin n) (d : ℕ) : bits (power X d) ≤ width X d := by
  obtain ⟨j,hj⟩ := greatest X i
  have hh : length X j ≤ volume X :=
    Finset.single_le_sum (f := length X) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [bits,power,hj,width]
  apply Nat.succ_le_succ
  apply Nat.size_le_size
  apply (exponent_le (X.pos j) n d).trans
  unfold length at hh
  omega

theorem quotient_size (i : Fin n) (d : ℕ) :
    quotient (X.height i).num.natAbs (X.height i).den (power X d) = Near.size X d i := by
  rw [output (X.pos i),Near.size,Near.step,Near.dyadic,power]

theorem size_width (i : Fin n) (hd : 0 < d) : bits (Near.size X d i) ≤ width X d := by
  rw [width_nat,width]
  exact Nat.succ_le_succ (Nat.size_le_size ((Near.size_le X d hd i).trans (by omega)))

def work (d : ℕ) (i : Fin n) := budget (X.height i).num.natAbs (X.height i).den (power X d)

theorem work_le (i : Fin n) (hd : 0 < d) :
    work X d i ≤ length X i + (2*width X d + 1) := by
  rw [work,budget,quotient_size]
  have hw := size_width X i hd
  have he := power_width X i d
  have hi := (repr_pos (X.pos i)).2
  unfold length
  rw [← hi]
  omega

theorem run_height (d : ℕ) (i : Fin n) :
    (runHeight X d i).status = .halted ∧ result (runHeight X d i) = [↑(Near.size X d i)] ∧
    (runHeight X d i).time ≤ chargeBound (work X d i) := by
  obtain ⟨hp,he⟩ := repr_pos (X.pos i)
  have hh := run_spec (by omega : 0 < (X.height i).num.natAbs) (X.height i).den_pos (power X d)
  dsimp only at hh
  rw [quotient_size] at hh
  unfold runHeight work
  simpa only [← he] using hh

end DSA.RAM.Round
