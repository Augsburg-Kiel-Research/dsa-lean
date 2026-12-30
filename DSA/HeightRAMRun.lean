/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMEmit

@[expose] public section

/-!
# One compiled RAM program for both passes

All data words come from the input array. The execution proof starts
from zero registers and an empty memory and output buffer.
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

def phase (X : Instance (Fin n)) (ε : ℚ) (k : ℕ) :=
  (n+1)*(2*W X ε+1+1) + ∑ i ∈ range n, fee (k*allowance X ε i)

def cap (X : Instance (Fin n)) (ε : ℚ) (k : ℕ) :=
  (n+1)*W X ε + k*(n*W X ε + Round.volume X)

theorem phase_bound (X : Instance (Fin n)) (ε : ℚ) (k : ℕ) :
    phase X ε k ≤ fee (cap X ε k) := by
  have hh : (n+1)*(2*W X ε+1+1) ≤ fee ((n+1)*W X ε) := by
    apply le_trans _ (linear _)
    rw [mul_left_comm 100]
    exact Nat.mul_le_mul_left _ (by have := capacity X ε;omega)
  apply le_trans (Nat.add_le_add hh (fee_sum n (fun i => k*allowance X ε i)))
  rw [← mul_sum,sum_allowance]
  exact fee_add _ _

def main : Code :=
  start ▷ configure ▷ .loop guard scan ▷ pivot ▷ .loop guard emitOne

def amount (L w : ℕ) := 32*(L+1)*w

theorem sufficient (X : Instance (Fin n)) (ε : ℚ) :
    3*(cost ε + W X ε) + (5*W X ε + (cap X ε 3 + (W X ε + cap X ε 5))) ≤
      amount (N X ε) (W X ε) := by
  have hL : cost ε + Round.volume X = N X ε := (pair_sum _ _).symm
  have hn := room X ε
  have hw := capacity X ε
  have h₁ := Nat.mul_le_mul_right (W X ε) hn
  have h₂ := Nat.le_mul_of_pos_right (N X ε) (by omega : 0 < W X ε)
  unfold amount cap
  linarith

theorem execution (X : Instance (Fin n)) (he : 0 < ε) :
    ∃ t, Exec (input X ε) main {} t (fee (amount (N X ε) (W X ε))) ∧ Emitting X ε n t := by
  obtain ⟨s₁,h₁,ha⟩ := start_spec X he
  obtain ⟨s₂,h₂,hb⟩ := configure_spec X ha
  obtain ⟨s₃,h₃,hc⟩ := iterate (t := guard) (c := 2*W X ε+1) (N := n) (Scanning X ε)
    (fun i => fee (3*allowance X ε i)) (fun _ hi _ h => h.toReady.check hi)
    (fun _ hi _ h => scan_spec h hi) hb
  obtain ⟨s₄,h₄,hd⟩ := pivot_spec (I := input X ε) hc he
  obtain ⟨s₅,h₅,hf⟩ := iterate (t := guard) (c := 2*W X ε+1) (N := n) (Emitting X ε)
    (fun i => fee (5*allowance X ε i)) (fun _ hi _ h => h.toReady.check hi)
    (fun _ hi _ h => emit_spec h hi he) hd
  refine ⟨s₅,(h₁.seq (h₂.seq ((h₃.weaken (phase_bound X ε 3)).seq
    (h₄.seq (h₅.weaken (phase_bound X ε 5)))))).weaken ?_,hf⟩
  apply le_trans _ (fee_mono (sufficient X ε))
  apply le_trans _ (fee_add _ _)
  apply Nat.add_le_add_left
  apply le_trans _ (fee_add _ _)
  apply Nat.add_le_add_left
  apply le_trans _ (fee_add _ _)
  exact Nat.add_le_add_left (fee_add _ _) _

def program : Program := main.program

def fuel (X : Instance (Fin n)) (ε : ℚ) :=
  timeBound main (fee (amount (inputLength (input X ε)) (W X ε)))

theorem run_spec (X : Instance (Fin n)) (he : 0 < ε) :
    let t := runFor program (input X ε) (fuel X ε)
    t.status = .halted ∧
      result t = exponent X ε :: List.ofFn (fun i => (Near.size X (Rounding.accuracy ε) i:ℤ)) ∧
      t.time ≤ fuel X ε := by
  obtain ⟨t,ht,hr⟩ := execution X he
  have hh := executes ht
  dsimp only at hh
  rw [hr.out,List.reverse_reverse,output_eq] at hh
  exact hh

end DSA.RAM.Height
