/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMRun

@[expose] public section

/-!
# Quasilinear time in the actual stream length

The input measurement is the sum of the signed word lengths in the
array. The constant includes the compiler's charge for jump addresses
in this fixed program.
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

def measure (L d : ℕ) := L.size + d.size + 22

def overhead := 28800 * penalty program + 1

theorem data_log {L w k : ℕ} (hL : 0 < L) (hw : 0 < w) (h : w ≤ measure L k) :
    (3*amount L w).log2+1 ≤ 3*measure L k := by
  have hh : 0 < 3*amount L w := by unfold amount;positivity
  rw [← Round.size_log hh,amount,← mul_assoc,← mul_assoc]
  have h₁ := width_prod (3*32*(L+1)) w
  have h₂ := width_prod (3*32) (L+1)
  have h₃ := (width_mono (by omega : L+1 ≤ 2*L)).trans (width_prod 2 L)
  have h₄ : w.size ≤ w := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [show bits (3*32:ℕ) = 8 by rfl] at h₂
  rw [show bits (2:ℕ) = 3 by rfl] at h₃
  simp only [Round.width_nat] at h₁ h₂ h₃
  unfold measure at *
  omega

theorem cost_bound (X : Instance (Fin n)) (he : 0 < ε) :
    fuel X ε ≤ overhead*(inputLength (input X ε)+1)*
      (measure (inputLength (input X ε)) (Rounding.accuracy ε))^3 := by
  let L := N X ε
  let k := measure L (d ε)
  have hk : 0 < k := by unfold k measure;omega
  have hL : 0 < L := by unfold L;have := room X ε;omega
  have hw : 0 < W X ε := by have := capacity X ε;omega
  have hh : W X ε ≤ k := word_bound he X
  have hd := data_log hL hw hh
  have hb : fee (amount L (W X ε)) ≤ 28800*(L+1)*k^3 := by
    calc
      _ ≤ 100*(32*(L+1)*k)*(3*k)^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh)) (Nat.pow_le_pow_left hd _)
      _ = _ := by ring
  change fee (amount L (W X ε))*penalty program+1 ≤ overhead*(L+1)*k^3
  have hh := Nat.mul_le_mul_right (penalty program) hb
  have hp : 1 ≤ (L+1)*k^3 := by exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos hk)
  unfold overhead
  linarith

def coefficient := overhead * 2 * 22^3

def time (L d : ℕ) := coefficient * (d.size+1)^3 * L * (L.log2+2)^3

theorem quasilinear (X : Instance (Fin n)) (he : 0 < ε) :
    fuel X ε ≤ time (inputLength (input X ε)) (Rounding.accuracy ε) := by
  apply (cost_bound X he).trans
  let L := inputLength (input X ε)
  let k := Rounding.accuracy ε
  have hL : 0 < L := by change 0 < N X ε;have := room X ε;omega
  have h : measure L k ≤ 22*(k.size+1)*(L.log2+2) := by
    unfold measure
    rw [Round.size_log hL]
    nlinarith
  calc
    _ ≤ overhead*(2*L)*(22*(k.size+1)*(L.log2+2))^3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (show L+1 ≤ 2*L by omega)) (Nat.pow_le_pow_left h _)
    _ = time L k := by unfold time coefficient;ring

/-- The nonempty case emits the same signed exponent used by
`Near.compact`. For zero heights the sole output word is zero. -/
theorem round_heights (X : Instance (Fin n)) (he : 0 < ε) :
    let k := Rounding.accuracy ε
    let I := input X ε
    let s := runFor program I (time (inputLength I) k)
    s.status = .halted ∧ result s =
      (if n = 0 then 0 else Round.power X k) :: List.ofFn (fun i => (Near.size X k i:ℤ)) ∧
      s.time ≤ time (inputLength I) k := by
  obtain ⟨hs,ho,ht⟩ := run_spec X he
  have hl := quasilinear X he
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  have hh : runFor program (input X ε) (time (inputLength (input X ε)) (Rounding.accuracy ε)) =
      runFor program (input X ε) (fuel X ε) := by
    rw [hr,runFor,run_add]
    exact run_absorbed _ _ (by change (runFor program _ _).status ≠ _;simp [hs]) _
  dsimp only
  rw [hh]
  exact ⟨hs,ho,ht.trans hl⟩

end DSA.RAM.Height
