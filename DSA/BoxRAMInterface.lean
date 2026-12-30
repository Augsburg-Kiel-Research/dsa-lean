/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMColumns
public import DSA.BoxColumn
public import DSA.GroupScale

@[expose] public section

/-!
# Interface to the varying-height auxiliary boxing kernel

The input uses local labels in the interval [0,n). The first two
columns contain integer endpoint ranks, and heights are scaled by
s. The output is a permutation of the local labels with numerators
and positive denominators for their addresses.
-/
namespace DSA.RAM.UnitHeap.Multi
open Exact

structure Args (B W n s q H : ℕ) (τ : ℚ) (X : Instance ℕ)
    (l r h : ℕ → ℕ) (m : Mem) : Prop extends Input B W n X l r m where
  height : Vector m 220 (fields n h)
  parameter : m 221 = q
  scale : m 222 = s
  capCode : Grouping.Code s (τ^18) (m 223)
  scaled : ∀ i < n, Grouping.Code s (X.height i) (h i)
  horizon : ∀ i < n, r i ≤ H
  nonempty : 0 < n
  positive : 0 < s
  lower : 0 < τ
  upper : τ ≤ 1/1000
  resolution : q = ⌈τ⁻¹⌉₊
  tiny : ∀ i < n, X.height i ≤ τ^40
  load : ∀ t, Box.amount X (List.range n) t ≤ τ^18
  width_lower : (s+n+q+H+2)^256 ≤ W
  width_upper : W^8 ≤ B

def encode (num den : ℕ → ℕ) (zs : List ℕ) :=
  zs.flatMap fun i => [i,num i,den i]

def Answer (n : ℕ) (τ : ℚ) (X : Instance ℕ) (t : Mem) : Prop :=
  ∃ (zs : List ℕ) (num den : ℕ → ℕ) (y : ℕ → ℚ),
    zs.Perm (List.range n) ∧ Vector t 224 (encode num den zs) ∧
    Box.Inside X ((1+τ)*τ^18) (List.range n) y ∧
    ∀ i < n, 0 < den i ∧ Grouping.Code (den i) (y i) (num i)

def work (i : ℕ) := (132 ≤ i ∧ i ≤ 219) ∨ (224 ≤ i ∧ i ≤ 255)
def rate (q W : ℕ) := (q+W.size+2)^256

def Kernel (c : Cmd) : Prop :=
  ∀ {B W n s q H τ X l r h m}, Args B W n s q H τ X l r h m → ∀ I : Words,
    Produces B I c m (rate q W*n) work (Answer n τ X)

end DSA.RAM.UnitHeap.Multi
