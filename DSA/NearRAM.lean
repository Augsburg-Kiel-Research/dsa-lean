/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMUnitKernel
public import DSA.BoxReturnKernel
public import DSA.GroupCohortRAMAuxMulti
public import DSA.GroupKernel
public import DSA.PeakRAMPipelineFuel

@[expose] public section

/-!
# Theorem 3. Nearly linear dependence on input length

Jansen and Mömke, [Hexagon 2612.11505v1](https://hexagonmath.org/2612.11505v1).

The serial program is fixed before the input and the accuracy are known.
Its running time includes the cost of addressing, intermediate streams
and the emitted answer. The fuel parameter in the evaluator is external
to the machine. Any larger bound gives exactly the same run result.
-/

namespace DSA.RAM
open Peak.Pipeline Peak.Pipeline.Bank

def reductionProgram :=
  reduce (UnitHeap.Multi.multi (UnitHeap.unitMachine UnitHeap.Recovery.program))

theorem reduction_correct : Kernel reductionProgram :=
  reduce_spec (UnitHeap.Multi.multi_spec (UnitHeap.unitMachine_spec UnitHeap.Recovery.spec))

def storage := Bank.Network.algorithm reductionProgram

theorem storage_valid : storage.wired = true ∧ storage.emits = true :=
  Bank.Network.valid reductionProgram

end DSA.RAM

namespace DSA
open RAM RAM.Peak.Pipeline RAM.Peak.Pipeline.Bank

set_option exponentiation.threshold 512

/-- All input heights and endpoints are rational. Approximation is against
every feasible real packing. The output encodes the dyadic bottoms using
one signed exponent. For integral heights the same encoding also gives an
integral packing by reading each dyadic bottom with its fraction discarded. -/
theorem ram_storage_allocation :
    ∃ C A : ℕ, ∀ {n : ℕ} (X : Instance (Fin n)) {ε : ℚ}, 0 < ε → ε ≤ 1 →
      let I := endpoints X
      let J := Height.input X ε
      let L := inputLength I + inputLength J
      let d := ⌈1/ε⌉₊
      let T := C * 2^(2^(A*d*(d.log2+1))) * (L+1)*((L+1).log2+2)^306
      let r := storage.run I J T
      r.ok = true ∧ r.time ≤ T ∧ volume r.out ≤ r.time ∧
        (∀ k ≥ r.time, storage.run I J k = r) ∧
        ∃ (e : ℤ) (y : Fin n → ℕ) (H : ℝ), r.out = e :: Exact.output y ∧
          (∀ i, y i ≤ 64*n^2*d) ∧
          X.Approx (1+ε) (fun i => (2:ℝ)^e * y i) H ∧
          (∀ h, X.Integral h →
            X.Approx (1+ε) (fun i => (⌊(2:ℝ)^e * y i⌋₊ : ℝ)) H) := by
  refine ⟨66048*coefficient (rate reductionProgram),exponent,?_⟩
  intro n X ε he h1
  have hh := Bank.machine reduction_correct X he h1
  dsimp only [duration,time] at hh
  rw [← mul_assoc 66048,← mul_assoc 66048,← mul_assoc 66048] at hh
  obtain ⟨ho,ht,e,y,H,hout,hbound,ha⟩ := hh
  exact ⟨ho,ht,Bank.Network.output_cost _ _ _ storage_valid.2,
    fun _ hk => Bank.Network.stable ho hk,e,y,H,hout,hbound,ha,
    fun _ hi => ⟨hi.floor_fits ha.1,ha.2⟩⟩

end DSA
