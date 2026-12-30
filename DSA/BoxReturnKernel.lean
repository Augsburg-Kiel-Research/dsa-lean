/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReturnLoop
public import DSA.BoxReturnCount
public import DSA.BoxReturnStage

@[expose] public section

namespace DSA.RAM.UnitHeap.Recovery
open Exact Exact.Term
open Exact.VectorSort (indices)
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s W K : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs is : List ℕ} {e : E} {S : ℕ → Prop} {X : Instance ℕ} {l r f : ℕ → ℕ}


/-- Assemble the band stream in descending order, run the component sweep
and read the last group number if any triple was emitted. -/
def program := setup ▷ stage ▷ countGroups

theorem allowance (W x K : ℕ) :
    49*traffic W x + 7 + iterations W x K + (10000*traffic W x + 8) ≤ auxRate W x K := by
  have hp := traffic_len W x
  have hh : K ≤ K * traffic W x := Nat.le_mul_of_pos_right _ (by omega)
  unfold auxRate iterations perBand
  rw [Nat.mul_add K,← Nat.mul_assoc K,Nat.mul_comm K 1000,Nat.mul_assoc,
    Nat.mul_add (2^30*_),Nat.mul_assoc (2^30) _ K,Nat.mul_comm (traffic W x) K]
  omega

theorem spec : RecoveryKernel program := by
  intro B W n b s X l r m xs f K h hl _ hw hf hk hx hK I
  refine (setup_spec h hl (by omega) hf hk hx hK I).both
    (j:=10000*traffic W xs.length + 8) ?_ (allowance ..) (by unfold zone auxWork;omega)
  intro t gt ht
  have hp := h.next gt (by unfold zone;omega)
  refine (stage_spec hp hl hw hf hk (gt.pair hx (by decide) (by decide)) ht I).both
    (j:=8) ?_ le_rfl (fun _ h => h)
  intro u gu hu
  exact (count_spec X b K f xs hu I).weaken le_rfl (by unfold dest auxWork;omega)
    (fun _ gg he => ⟨gg.buffer hu,he⟩)

end DSA.RAM.UnitHeap.Recovery
