/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMTerm

@[expose] public section

/-!
# Stable radix sorting of a vector of natural keys

The current list contains original indices. A pass visits the list
twice, emitting the zero-bit entries and then the one-bit entries.
Stability at each pass gives lexicographic sorting by the low p
bits followed by the original index.
-/

namespace DSA.RAM.Exact.VectorSort
open Block Term
open scoped DSA.RAM.Block

def low (key : ℕ → ℕ) (p i : ℕ) := key i % 2^p

def bit (key : ℕ → ℕ) (p i : ℕ) := key i / 2^p % 2

def testBit (key : ℕ → ℕ) (p b i : ℕ) := decide (bit key p i = b)

def shuffle (key : ℕ → ℕ) (p : ℕ) (xs : List ℕ) :=
  xs.filter (testBit key p 0) ++ xs.filter (testBit key p 1)

def indices (key : ℕ → ℕ) (n : ℕ) : ℕ → List ℕ
  | 0 => List.range n
  | p+1 => shuffle key p (indices key n p)

def Before (k : ℕ → ℕ) (i j : ℕ) := k i < k j ∨ (k i = k j ∧ i < j)

variable {key : ℕ → ℕ} {n p b i j U : ℕ} {xs : List ℕ}

theorem bit_lt (key : ℕ → ℕ) (p i : ℕ) : bit key p i < 2 := Nat.mod_lt _ (by decide)

theorem low_succ (key : ℕ → ℕ) (p i : ℕ) :
    low key (p+1) i = low key p i + 2^p*bit key p i := by
  rw [low,pow_succ,Nat.mod_mul]; rfl

theorem shuffle_perm (key : ℕ → ℕ) (p : ℕ) (xs : List ℕ) :
    (shuffle key p xs).Perm xs := by
  have he : testBit key p 1 = fun i => !(testBit key p 0 i) := by
    funext i
    have := bit_lt key p i
    apply Bool.eq_iff_iff.mpr
    simp [testBit]
    omega
  rw [shuffle,he]
  exact List.filter_append_perm _ _

theorem perm (key : ℕ → ℕ) (n p : ℕ) : (indices key n p).Perm (List.range n) := by
  induction p with
  | zero => exact List.Perm.refl _
  | succ p ih => exact (shuffle_perm _ _ _).trans ih

@[simp] theorem length (key : ℕ → ℕ) (n p : ℕ) : (indices key n p).length = n :=
  (perm _ _ _).length_eq.trans List.length_range

@[simp] theorem member : i ∈ indices key n p ↔ i < n :=
  (perm _ _ _).mem_iff.trans List.mem_range

theorem one_bucket (hs : xs.Pairwise (Before (low key p))) (b : ℕ) :
    (xs.filter (testBit key p b)).Pairwise (Before (low key (p+1))) := by
  apply (hs.filter _).imp_of_mem
  intro i j hi hj ho
  have hu : bit key p i = b := of_decide_eq_true (List.mem_filter.mp hi).2
  have hv : bit key p j = b := of_decide_eq_true (List.mem_filter.mp hj).2
  rw [Before,low_succ,low_succ,hu,hv]
  unfold Before at ho
  omega

theorem shuffle_order (hs : xs.Pairwise (Before (low key p))) :
    (shuffle key p xs).Pairwise (Before (low key (p+1))) := by
  refine List.pairwise_append.mpr ⟨one_bucket hs _,one_bucket hs _,?_⟩
  intro i hi j hj
  have hu : bit key p i = 0 := of_decide_eq_true (List.mem_filter.mp hi).2
  have hv : bit key p j = 1 := of_decide_eq_true (List.mem_filter.mp hj).2
  left
  rw [low_succ,low_succ,hu,hv,mul_zero,mul_one,add_zero]
  exact (Nat.mod_lt _ (show 0 < 2^p by positivity)).trans_le (Nat.le_add_left _ _)

theorem ordered (key : ℕ → ℕ) (n p : ℕ) : (indices key n p).Pairwise (Before (low key p)) := by
  induction p with
  | zero =>
    rw [indices]
    apply List.pairwise_lt_range.imp
    intro i j h
    exact Or.inr ⟨by simp [low,Nat.mod_one],h⟩
  | succ p ih => exact shuffle_order ih

theorem stable (hk : ∀ i < n, key i ≤ U) :
    (indices key n U.size).Pairwise (Before key) := by
  have hl (i) (hi : i ∈ indices key n U.size) : low key U.size i = key i :=
    Nat.mod_eq_of_lt ((hk _ (member.mp hi)).trans_lt (Nat.lt_size_self U))
  apply (ordered key n U.size).imp_of_mem
  intro i j hi hj h
  simpa only [Before,hl i hi,hl j hj] using h

theorem sorted (hk : ∀ i < n, key i ≤ U) :
    (indices key n U.size).Pairwise (fun i j => key i ≤ key j) :=
  (stable hk).imp (fun {_ _} h => h.elim le_of_lt (fun h => h.1.le))

end DSA.RAM.Exact.VectorSort
