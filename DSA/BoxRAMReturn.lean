/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMSolved

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}
variable {T' : Task}

open Box.Algorithm (Works empty sibling combineRows)
variable {F : Task}

def auxiliaryGroups (X : Instance ℕ) (b : ℕ) (f : ℕ → ℕ) (K : ℕ) (xs : List ℕ) :=
  (Box.Fast.auxiliary X b f K xs).map
    (fun g => Box.Fast.bundle g.reverse (fun i => f i % b))

def auxWork (i : ℕ) :=
  (150 ≤ i ∧ i ≤ 159) ∨ (161 ≤ i ∧ i ≤ 163) ∨ i = 165 ∨ (168 ≤ i ∧ i ≤ 190) ∨ i = 255

def auxRate (W x K : ℕ) := 2^30 * traffic W x * (K+1)

def RecoveryKernel (c : Cmd) : Prop :=
  ∀ {B W n b s X l r m} {xs : List ℕ} {f : ℕ → ℕ} {K : ℕ}, Params B W n b s X l r m →
    Labels n xs → xs.Nodup → 10+10*xs.length ≤ W →
    (∀ i ∈ xs, f i < K) → K ≤ W → Pair B 166 167 xs f m → m 168 = K →
    ∀ I : Words, Produces B I c m (auxRate W xs.length K) auxWork
      (fun t => Buffer B t 169 (unitCode 1 (auxiliaryGroups X b f K xs)) ∧
        t 170 = (auxiliaryGroups X b f K xs).length)

end DSA.RAM.UnitHeap
