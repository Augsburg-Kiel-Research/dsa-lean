/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSearch
public import DSA.SweepBoxes

@[expose] public section

/-!
# From a fractional comparison to acceptance of the sweep

The individual objects have already been placed. The remaining objects
are equal-height boxes with fractional assignments, each constant for its
whole lifetime. All supported pairs must be compatible. Rounding within
this support preserves compatibility and uses at most (m + 1) B extra
load per destination. The sweep itself receives no fractional data.
-/

namespace DSA.Sweep

open Finset

variable {ι : Type} {m : ℕ}

structure Comparison (ι : Type) (m : ℕ) where
  boxes : Finset ι
  B : ℚ
  fixed : ι → ℕ
  route : ι → Fin m → ℕ
  w : ι → Fin m → ℚ

namespace Comparison

variable [DecidableEq ι] [Fintype ι] (C : Comparison ι m) (G : Layout ι m)
  (X : Instance ι) (cap : ℕ)

def Support (i : ι) (c : ℕ) : Prop :=
  (i ∉ C.boxes ∧ c = C.fixed i) ∨
    (i ∈ C.boxes ∧ ∃ d, 0 < C.w i d ∧ c = C.route i d)

def individual (d : Fin m) (i : ι) : ℚ :=
  if (G.choice i (C.fixed i)).dest = some d then X.height i else 0

def fractionalLoad (d : Fin m) (t : ℚ) : ℚ :=
  demand X (univ \ C.boxes) (C.individual G X d) t +
    C.B * demand X C.boxes (fun i => C.w i d) t

structure Witness : Prop where
  positive : 0 < C.B
  common : ∀ i ∈ C.boxes, X.height i = C.B
  nonneg : ∀ i ∈ C.boxes, ∀ d, 0 ≤ C.w i d
  sums : ∀ i ∈ C.boxes, ∑ d, C.w i d = 1
  shared : ∀ i ∈ C.boxes, ∀ d, 0 < C.w i d → (G.choice i (C.route i d)).dest = some d
  legal : ∀ i c, C.Support i c → c ≤ cap ∧ G.Legal X i c
  pairs : ∀ i j, i ≠ j → X.Meet i j → ∀ c b, C.Support i c → C.Support j b →
    G.Compatible i c j b
  budget : ∀ d t, C.fractionalLoad G X d t + (1 + (m:ℚ))*C.B ≤ G.budget d

def place (f : ι → Fin m) (i : ι) : ℕ :=
  if i ∈ C.boxes then C.route i (f i) else C.fixed i

variable {C G X cap} {f : ι → Fin m}

omit [Fintype ι] in
theorem support_place (hf : ∀ i ∈ C.boxes, 0 < C.w i (f i)) (i : ι) :
    C.Support i (C.place f i) := by
  by_cases hi : i ∈ C.boxes
  · exact Or.inr ⟨hi, f i, hf _ hi, by simp [place,hi]⟩
  · exact Or.inl ⟨hi, by simp [place,hi]⟩

theorem Witness.load (h : C.Witness G X cap) (hf : ∀ i ∈ C.boxes, 0 < C.w i (f i))
    (d : Fin m) (t : ℚ) :
    ∑ i ∈ X.live t, (if (G.choice i (C.place f i)).dest = some d then X.height i else 0) =
      demand X (univ \ C.boxes) (C.individual G X d) t +
      C.B * demand X C.boxes (fun i => if f i = d then 1 else 0) t := by
  rw [Instance.live, sum_filter, ← sum_sdiff (subset_univ C.boxes)]
  unfold demand
  rw [mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [place, (mem_sdiff.mp hi).2, individual]
  · apply sum_congr rfl
    intro i hi
    simp only [place, ite_eq_left hi, h.shared i hi _ (hf i hi), h.common i hi, Option.some.injEq]
    by_cases ht : X.Active i t <;> by_cases he : f i = d <;> simp [ht, he]

theorem Witness.admissible [Nonempty (Fin m)] (h : C.Witness G X cap) :
    ∃ x, G.Admissible X cap x := by
  have hd := arbitrary_discrepancy X C.boxes C.w h.nonneg h.sums
  obtain ⟨f, hf, he⟩ := hd _ (Subset.refl C.boxes)
  refine ⟨C.place f, fun i => h.legal i _ (support_place hf i),
    fun i j hij hm => h.pairs i j hij hm _ _ (support_place hf i) (support_place hf j), ?_⟩
  intro t d
  rw [h.load hf]
  have hround := mul_le_mul_of_nonneg_left (he d t) h.positive.le
  rw [Fintype.card_fin] at hround
  have hb := h.budget d t
  unfold fractionalLoad at hb
  linarith

theorem Witness.accepts [Nonempty (Fin m)] (h : C.Witness G X cap)
    {ids : List ι} (hn : ids.Nodup) (hall : ∀ i, i ∈ ids) :
    ∃ y, assign X (G.rules X) cap ids = some y :=
  (G.search_iff X cap hn hall).mpr h.admissible

end Comparison

end DSA.Sweep
