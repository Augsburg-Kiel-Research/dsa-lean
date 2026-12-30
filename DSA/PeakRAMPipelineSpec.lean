/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInit
@[expose] public section

namespace DSA.RAM.Peak.Pipeline
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! The grouping stage emits one contiguous list. Its first part is
the ranked integer problem and its tail is the data for recovery. -/

def ticks (n d : ℕ) :=
  Init.cost n d + (n+1)*((Init.bound n d).size+Init.q d+Init.rows d+2)^300

def Kernel (p : Cmd) : Prop :=
  ∀ {n d : ℕ} [Nonempty (Fin n)] (X : Instance (Fin n)) {ε : ℚ}
    (he : 0 < ε) (_h1 : ε ≤ 1) (hd : 1/ε ≤ d),
    let hd' : 0 < d := by exact_mod_cast (one_div_pos.mpr he).trans_le hd
    let B := Init.bound n d
    ∃ (A : Machine.SweepTape.Projection n) (c : Restore.Encoding X d A)
      (v : Mem) (ys : List ℤ) (x : ℕ),
      Nominal.Emits B (Init.data X d) p Order.blank v ys x ∧
      x ≤ ticks n d ∧ Nominal.Finished X ε hd' A c B ys

end DSA.RAM.Peak.Pipeline
