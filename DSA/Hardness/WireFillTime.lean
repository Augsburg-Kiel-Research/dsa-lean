/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireFill
public import DSA.Hardness.WireReduction
public import DSA.Hardness.BasicFill
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Polynomial time for the filled binary reduction

The construction works on unary slot numbers and heights until
the final conversion to binary. Their sizes on the reduction image
are controlled by the original, unfilled instance.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime
open Triples Cslib.Complexity Cslib.Logic.PL

variable {α : Type} {e : α ↪ List Bool} {K N t : α → ℕ} {s : α → List Job}

@[fun_prop]
theorem poly_mass (hs : ComputableInPolyTime s e (encList encJob))
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => mass (s x) (t x)) e encUnary := by
  unfold mass
  apply unary_sum.comp
  apply mapWithInput hs
  polytime

@[fun_prop]
theorem poly_fill (hK : ComputableInPolyTime K e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hs : ComputableInPolyTime s e (encList encJob)) :
    ComputableInPolyTime (fun x => fill (K x) (N x) (s x)) e (encList encJob) := by
  polytime [fill]

namespace Fill
open ClauseInput (count)

def slots (M : ℕ) := 56*Basic.bits M*Basic.rows M+17+endSlot M

theorem slots_eq (φ : CNF ℕ) : slots (count φ) = (ClauseInput.output φ).T+1 := by
  rw [slots,endSlot,roots,firstSize,ClauseInput.output,
    (Basic.counts _ _).2]
  omega

theorem poly_slots : ComputableInPolyTime slots encUnary encUnary := by
  polytime [slots]

def schedule (φ : CNF ℕ) :=
  Wire.fill (ClauseInput.peak φ) (slots (count φ)) (Wire.schedule φ)

theorem schedule_correct (φ : CNF ℕ) :
    Prints (job ((ClauseInput.output φ).fill (ClauseInput.peak φ))) (schedule φ) := by
  rw [schedule,slots_eq]
  exact (Wire.schedule_correct φ).fill _

theorem length_bounds (φ : CNF ℕ) :
    let m := Basic.rows (count φ)
    let L := Basic.bits (count φ)
    (Wire.schedule φ).length ≤ (schedule φ).length ∧
    (schedule φ).length ≤ (Wire.schedule φ).length + m*(56*L*m+16) := by
  intro m L
  rw [schedule,slots_eq,(Wire.schedule_correct φ).fill_length]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left
    (Basic.constant_load (ClauseInput.source φ) (ClauseInput.count_bounds φ).1).2.2.2 _⟩

theorem poly_schedule :
    ComputableInPolyTime schedule encCNF (encList encJob) :=
  poly_fill (poly_peak.comp ClauseInput.poly_count) (poly_slots.comp ClauseInput.poly_count)
    Wire.poly_schedule

theorem binary_schedule :
    ComputableInPolyTime schedule encCNF (encList encBinaryJob) :=
  poly_binary_jobs poly_schedule

def reduce (f : CNF ℕ → CNF ℕ) (C : ℕ) (φ : CNF ℕ) : Query :=
  (C * Nat.clog 2 (ClauseInput.inputSize φ), ClauseInput.peak (f φ), schedule (f φ))

theorem poly_reduce {f : CNF ℕ → CNF ℕ} (C : ℕ) (hf : ComputableInPolyTime f encCNF encCNF) :
    ComputableInPolyTime (reduce f C) encCNF encQuery :=
  reduce_using hf (poly_accuracy C poly_inputSize) ClauseInput.poly_count poly_peak poly_schedule

end Fill
end DSA.Hardness.Wire
