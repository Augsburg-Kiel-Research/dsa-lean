/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Data.List.Pairwise

@[expose] public section

/-!
# Queues of requests

An order constraint applies to successive endpoints even when the
records have tied endpoints or the same lifetime. A queue label is
a way of certifying the existence of a suitable ordering.
-/

namespace DSA.Queue
variable {ι κ : Type}

def Ordered (X : Instance ι) (xs : List ι) : Prop :=
  xs.Pairwise fun i j => X.start i ≤ X.start j ∧ X.stop i ≤ X.stop j ∧ X.height i = X.height j

def Partition (X : Instance ι) (qs : List (List ι)) : Prop :=
  qs.flatten.Nodup ∧ (∀ i, i ∈ qs.flatten) ∧ ∀ xs ∈ qs, Ordered X xs

def Compatible (X : Instance ι) (id : ι → κ) : Prop :=
  ∀ i j, id i = id j → X.height i = X.height j ∧ (X.start i < X.start j → X.stop i ≤ X.stop j)

def before (X : Instance ι) (i j : ι) : Prop :=
  X.start i < X.start j ∨ (X.start i = X.start j ∧ X.stop i ≤ X.stop j)

instance (X : Instance ι) (i j : ι) : Decidable (before X i j) := by
  unfold before
  infer_instance

variable {X : Instance ι} {id : ι → κ}

theorem before_trans {i j k : ι} (h : before X i j) (g : before X j k) : before X i k := by
  rcases h with h | ⟨h,h'⟩ <;> rcases g with g | ⟨g,g'⟩
  · exact Or.inl (h.trans g)
  · exact Or.inl (h.trans_eq g)
  · exact Or.inl (h.trans_lt g)
  · exact Or.inr ⟨h.trans g,h'.trans g'⟩

theorem before_total (X : Instance ι) (i j : ι) : before X i j ∨ before X j i := by
  rcases lt_trichotomy (X.start i) (X.start j) with h | h | h
  · exact .inl (.inl h)
  · rcases le_total (X.stop i) (X.stop j) with g | g
    · exact .inl (.inr ⟨h,g⟩)
    · exact .inr (.inr ⟨h.symm,g⟩)
  · exact .inr (.inl h)

def order (X : Instance ι) (xs : List ι) := xs.mergeSort fun i j => decide (before X i j)

theorem order_perm (X : Instance ι) (xs : List ι) : (order X xs).Perm xs :=
  List.mergeSort_perm _ _

theorem Compatible.ordered (h : Compatible X id) (xs : List ι)
    (hs : ∀ i ∈ xs, ∀ j ∈ xs, id i = id j) : Ordered X (order X xs) := by
  have hp : (order X xs).Pairwise (before X) := by
    refine List.Pairwise.imp (R := fun i j => decide (before X i j) = true)
      (fun {_ _} he => of_decide_eq_true he) (List.pairwise_mergeSort ?_ ?_ xs)
    · intro i j k h g
      exact decide_eq_true (before_trans (of_decide_eq_true h) (of_decide_eq_true g))
    · intro i j
      simp [before_total X i j]
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have mem (i : ℕ) (hi : i < (order X xs).length) := (order_perm X xs).mem_iff.mp
    (List.getElem_mem hi)
  obtain ⟨he,hc⟩ := h _ _ (hs _ (mem i hi) _ (mem j hj))
  rcases List.pairwise_iff_getElem.mp hp i j hi hj hij with hs | ⟨hs,ht⟩
  · exact ⟨hs.le,hc hs,he⟩
  · exact ⟨hs.le,ht,he⟩

end DSA.Queue
