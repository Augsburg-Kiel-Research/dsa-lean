/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalOutput

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! The concrete enumeration keeps all box indices supplied by
the compressor. Every other label is located by counting preceding
positive entries of the classification vector. -/

open Restore Reduction

variable {n d b : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {γ : Type} {Y : Instance γ}

def observed (X : Instance (Fin n)) (d : ℕ) := screened (Restore.degree d) (Near.compact X d)
def size (X : Instance (Fin n)) (d b : ℕ) := b + before (observed X d) n

abbrev Family (X : Instance (Fin n)) (d : ℕ) (γ : Type) :=
  Labels (Restore.normalized X d) (Restore.degree d) γ

theorem zero (X : Instance (Fin n)) (hd : 0 < d) (i : Fin n) :
    observed X d i = 0 ↔ i ∈ selected X d := zero_iff (Restore.large hd) i

theorem nonzero (X : Instance (Fin n)) (hd : 0 < d) (i : Fin n) :
    observed X d i ≠ 0 ↔ i ∈ rest (Restore.normalized X d) (Restore.degree d) := by
  rw [ne_eq,zero X hd]
  simp [Restore.selected,Reduction.small,rest]

theorem observed_eq (X : Instance (Fin n)) (hd : 0 < d) (i : Fin n)
    (hi : observed X d i ≠ 0) : observed X d i =
      integerHeight (Restore.degree d) ((Restore.normalized X d).height i) := by
  have hh := mem_rest.mp ((nonzero X hd i).mp hi)
  change _ = integerHeight _ ((inPeakUnits (Near.compact X d)).height i)
  unfold Restore.normalized at hh
  simp [observed,screened,hh.not_ge]

def raw (X : Instance (Fin n)) (d : ℕ) (e : γ ≃ Fin b) : Family X d γ → ℕ
  | .inl i => b + before (observed X d) i.val.val
  | .inr j => (e j).val

theorem raw_lt (X : Instance (Fin n)) (hd : 0 < d) (e : γ ≃ Fin b) (j : Family X d γ) :
    raw X d e j < size X d b := by
  rcases j with i|j
  · have hh := (nonzero X hd i.val).mpr i.property
    exact Nat.add_lt_add_left (before_strict (observed X d) i.val hh i.val.isLt) b
  exact (e j).isLt.trans_le (Nat.le_add_right _ _)

theorem raw_injective (X : Instance (Fin n)) (hd : 0 < d) (e : γ ≃ Fin b) :
    Function.Injective (raw X d e) := by
  rintro (i|i) (j|j) he
  · rw [raw,raw,Nat.add_right_inj] at he
    rcases lt_trichotomy i.val.val j.val.val with h|h|h
    · exact ((before_strict _ _ ((nonzero X hd i.val).mpr i.property) h).ne he).elim
    · exact congrArg Sum.inl (Subtype.ext (Fin.ext h))
    exact ((before_strict _ _ ((nonzero X hd j.val).mpr j.property) h).ne he.symm).elim
  · rw [raw,raw] at he
    have := (e j).isLt
    omega
  · rw [raw,raw] at he
    have := (e i).isLt
    omega
  exact congrArg Sum.inr (e.injective (Fin.ext he))

theorem card_eq [Fintype γ] (X : Instance (Fin n)) (hd : 0 < d) (e : γ ≃ Fin b) :
    Fintype.card (Family X d γ) = size X d b := by
  have he : kept (observed X d) n = rest (Restore.normalized X d) (Restore.degree d) := by
    ext i
    simpa only [kept,Finset.mem_filter,Finset.mem_univ,true_and,i.isLt] using nonzero X hd i
  unfold Family Labels
  rw [size,before,he,Fintype.card_sum,Fintype.card_coe,
    Fintype.card_congr e,Fintype.card_fin,add_comm]

noncomputable def ids [Fintype γ] (X : Instance (Fin n)) (hd : 0 < d) (e : γ ≃ Fin b) :
    Family X d γ ≃ Fin (size X d b) :=
  Equiv.ofBijective (fun j => ⟨_,raw_lt X hd e j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => raw_injective X hd e (congrArg Fin.val h),
        (card_eq X hd e).trans (Fintype.card_fin _).symm⟩)

theorem ids_val [Fintype γ] (X : Instance (Fin n)) (hd : 0 < d) (e : γ ≃ Fin b)
    (j : Family X d γ) : (ids X hd e j).val = raw X d e j := rfl

abbrev Layout (X : Instance (Fin n)) (d : ℕ) (Y : Instance γ) :=
  Box.Layout (Restore.normalized X d) (tolerance d) (selected X d) Y

abbrev Compressed (X : Instance (Fin n)) (d : ℕ) {γ : Type} [Fintype γ] (Y : Instance γ) :=
  Box.Compressed (Restore.normalized X d) (tolerance d) (selected X d) Y

variable [Fintype γ]

noncomputable def packet (hd : 0 < d) (l : Layout X d Y) (e : γ ≃ Fin b) :=
  projection l (ids X hd e)

theorem count_le (hd : 0 < d) (hc : Compressed X d Y) (e : γ ≃ Fin b) : size X d b ≤ n :=
  (card_eq X hd e).symm.le.trans ((cardinality hc).trans (Fintype.card_fin _).le)

theorem owner_individual (hd : 0 < d) (l : Layout X d Y) (e : γ ≃ Fin b) (i : Fin n)
    (hi : observed X d i ≠ 0) :
    ((packet hd l e).owner i).val = b + before (observed X d) i.val := by
  have hh := mem_rest.mp ((nonzero X hd i).mp hi)
  change (ids X hd e (host l i)).val = _
  rw [ids_val]
  unfold Reduction.host
  rw [dite_eq_right hh.not_ge,raw]

theorem owner_tiny (hd : 0 < d) (l : Layout X d Y) (e : γ ≃ Fin b) (i : ↥(selected X d)) :
    ((packet hd l e).owner i.val).val = (e (l.host i)).val := by
  change (ids X hd e (host l i.val)).val = _
  rw [ids_val]
  unfold Reduction.host
  rw [dite_eq_left ((mem_small (X := Restore.normalized X d) (D := Restore.degree d)).mp i.property),raw]
  rfl

end DSA.RAM.Peak.Nominal
