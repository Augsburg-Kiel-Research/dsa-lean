/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMUnitBound

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

/-- Unit-height grouping, parametrized only by the last recovery scan.
The main walk descends and returns using immutable stack frames. -/
def unitMachine (recover : Cmd) :=
  branch .less (.lit 0) (length 134)
    (computeRows ▷ fillUnit recover)
    (blank 135 ▷ set (.lit 136) (.lit 0))

theorem emptyAnswer (X : Instance ℕ) (b s : ℕ) (hx : Vector m 135 [])
    (hn : m 136 = 0) : UnitAnswer b s X [] m := by
  refine ⟨[],by simp [Box.Fast.LocatedCorrect],⟨?_,?_,?_⟩,hx,hn⟩
  · exact List.Perm.refl _
  · simp [Box.Fast.groups]
  · simp [Box.Fast.groups,Box.committed]

theorem unitMachine_spec (hc : RecoveryKernel c) : UnitKernel (unitMachine c) := by
  intro B W n b s X l r xs m h I
  have hw : xs.length ≤ W := by have := h.enough;omega
  have hk := unit_total h.rowsPos h.stripsPos hw
  have hh : Produces B I (unitMachine c) m (unitTotal W b s xs.length)
      unitWork (UnitAnswer b s X xs) := by
    refine Produces.branch ((lit 0).lt h.items.length) ?_ ?_
    · intro hn
      refine (computeRows_spec h hn I).both (j:=fillCost W b s xs.length)
        ?_ le_rfl (by unfold zone unitWork;omega)
      rintro t gt ⟨v,hv,hr⟩
      have hp := h.params.next gt (by unfold zone;omega)
      exact (fillUnit_spec hc hp (gt.vector h.items (by decide)) h.labelsOK h.nodup
        h.enough hv hr I).relax le_rfl (by unfold zone unitWork;omega)
    · intro hn
      have he : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      have hd : 6+1 ≤ solveCost W b s 0 + fillCost W b s 0 := by
        unfold fillCost
        omega
      refine (blank_spec (d:=135) B I m).both (j:=1) ?_ hd
        (by unfold dest unitWork;omega)
      intro t gt ht
      refine (scalar (d:=136) (lit 0) (Nat.zero_le B)).weaken le_rfl
        (by unfold dest unitWork;omega) ?_
      exact fun _ hh he => emptyAnswer X b s (hh.vector ht (by decide)) he
  exact hh.relax hk (fun _ h => h)

end DSA.RAM.UnitHeap
