/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveDraw

/-!
# Consistency of frozen and resampled cells

A row consists of address atoms. At each level a cell is identified by its
integer label. All atoms in a cell share their coarser labels, and each
mask is a union of cells of its own level. Thresholds start at zero in this
indexing. A threshold of D leaves no eligible grid.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {A : Type*} {D : ℕ}

structure Grid (A : Type*) (D : ℕ) where
  cell : Fin D → A → ℕ
  nested : ∀ ⦃i j⦄, i ≤ j → ∀ ⦃x y⦄, cell j x = cell j y → cell i x = cell i y

structure Mask (G : Grid A D) where
  covered : Fin D → A → Bool
  nested : ∀ ⦃i j⦄, i ≤ j → ∀ x, covered j x → covered i x
  whole : ∀ j x y, G.cell j x = G.cell j y → covered j x = covered j y

variable {G : Grid A D}

namespace Mask

def cutoff (M : Mask G) (x : A) :=
  (univ.filter fun j => M.covered j x).sup fun j => j.val + 1

theorem bounded (M : Mask G) (x : A) : M.cutoff x ≤ D :=
  Finset.sup_le fun j _ => j.isLt

theorem high_iff (M : Mask G) (j : Fin D) (x : A) :
    j.val < M.cutoff x ↔ M.covered j x := by
  rw [cutoff, Finset.lt_sup_iff]
  constructor
  · rintro ⟨i,hi,hlt⟩
    exact M.nested (Fin.le_def.mpr (Nat.le_of_lt_succ hlt)) x (mem_filter.mp hi).2
  · intro h
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,Nat.lt_succ_self _⟩

/-- On a gap at j, the mask at j is the last one containing the point. -/
theorem gap (M : Mask G) {j : Fin D} {x : A}
    (h : M.covered j x) (h' : ∀ i, j < i → M.covered i x = false) :
    M.cutoff x = j.val + 1 := by
  apply le_antisymm _ ((M.high_iff j x).mpr h)
  apply Finset.sup_le
  intro i hi
  by_contra hn
  have hlt : j < i := Fin.lt_def.mpr (by omega)
  have hc := (mem_filter.mp hi).2
  simp [h' i hlt] at hc

end Mask

structure Status (D : ℕ) where
  threshold : ℕ
  index : Fin D
  deriving DecidableEq

namespace Status

/-- An unavailable point keeps its index forever. -/
def frozen (a : Status D) : Prop := a.index.val < a.threshold

def renew (a : Status D) (k : ℕ) (z : Fin (Draw.samples D)) : Status D :=
  let v := max a.threshold k
  if hv : v ≤ a.index.val then
    ⟨v,Draw.draw z ⟨v,lt_of_le_of_lt hv a.index.isLt⟩⟩
  else ⟨v,a.index⟩

theorem threshold_renew (a : Status D) (k : ℕ) (z : Fin (Draw.samples D)) :
    (a.renew k z).threshold = max a.threshold k := by
  simp only [renew]
  split <;> rfl

theorem index_frozen {a : Status D} {k : ℕ} (z : Fin (Draw.samples D))
    (h : a.index.val < max a.threshold k) :
    (a.renew k z).index = a.index ∧ (a.renew k z).frozen := by
  simp [renew, frozen, not_le.mpr h, h]

theorem index_active {a : Status D} {k : ℕ} (z : Fin (Draw.samples D))
    (h : max a.threshold k ≤ a.index.val) :
    (a.renew k z).threshold ≤ (a.renew k z).index.val := by
  simp only [renew, h, ↓reduceDIte]
  exact Draw.eligible z ⟨_,lt_of_le_of_lt h a.index.isLt⟩

end Status

namespace Grid

/-- Agreement at the parent level of j. For the coarsest level, the
entire row is one parent cell. -/
def common (G : Grid A D) (j : Fin D) (x y : A) :=
  ∀ i, i < j → G.cell i x = G.cell i y

structure Coherent (G : Grid A D) (a : A → Status D) : Prop where
  high : ∀ j x y, G.cell j x = G.cell j y →
    (j.val < (a x).threshold ↔ j.val < (a y).threshold)
  sync : ∀ j x y, G.common j x y → (a x).threshold ≤ j.val →
    (a y).threshold ≤ j.val → a x = a y
  constant : ∀ x y, G.cell (a x).index x = G.cell (a x).index y →
    (a x).index = (a y).index

def start (first : Fin D) (z : Fin (Draw.samples D)) (_ : A) : Status D :=
  ⟨first.val, Draw.draw z first⟩

theorem coherent_start (G : Grid A D) (first : Fin D) (z : Fin (Draw.samples D)) :
    G.Coherent (start first z) :=
  ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

def resample (a : A → Status D) (M : Mask G) (z : Fin (Draw.samples D)) (x : A) :=
  (a x).renew (M.cutoff x) z

variable {a : A → Status D}

theorem Coherent.high_step (h : G.Coherent a) (M : Mask G) (z : Fin (Draw.samples D))
    (j : Fin D) (x y : A) (he : G.cell j x = G.cell j y) :
    j.val < (resample a M z x).threshold ↔ j.val < (resample a M z y).threshold := by
  simp only [resample, Status.threshold_renew, lt_max_iff, M.high_iff,
    h.high j x y he, M.whole j x y he]

theorem Coherent.sync_step (h : G.Coherent a) (M : Mask G) (z : Fin (Draw.samples D))
    (j : Fin D) (x y : A) (he : G.common j x y)
    (hx : (resample a M z x).threshold ≤ j.val)
    (hy : (resample a M z y).threshold ≤ j.val) :
    resample a M z x = resample a M z y := by
  simp only [resample, Status.threshold_renew, max_le_iff] at hx hy
  have eq := h.sync j x y he hx.1 hy.1
  have same (i : Fin D) (hi : i < j) : i.val < M.cutoff x ↔ i.val < M.cutoff y := by
    rw [M.high_iff, M.high_iff, M.whole i x y (he i hi)]
  have cut : M.cutoff x = M.cutoff y := by
    rcases lt_trichotomy (M.cutoff x) (M.cutoff y) with hlt | h' | hgt
    · have h₁ := hlt.trans_le hy.2
      have h₂ := same ⟨_,h₁.trans j.isLt⟩ h₁
      exact False.elim (lt_irrefl _ (h₂.mpr hlt))
    · exact h'
    · have h₁ := hgt.trans_le hx.2
      have h₂ := same ⟨_,h₁.trans j.isLt⟩ h₁
      exact False.elim (lt_irrefl _ (h₂.mp hgt))
  rw [resample, resample, eq, cut]

/-- At every step the sampled index specifies a complete cell. Freezing
can never leave only part of a previous cell available. -/
theorem Coherent.step (h : G.Coherent a) (M : Mask G) (z : Fin (Draw.samples D)) :
    G.Coherent (resample a M z) where
  high := h.high_step M z
  sync := h.sync_step M z
  constant x y he := by
    rcases lt_or_ge (a x).index.val (max (a x).threshold (M.cutoff x)) with hf | ha
    · have hx : (resample a M z x).index = (a x).index := (Status.index_frozen z hf).1
      rw [hx] at he ⊢
      have eq := h.constant x y he
      have ht := (h.high_step M z _ _ _ he).mp
      simp only [resample,Status.threshold_renew,eq] at ht
      have hy := ht (eq ▸ hf)
      rw [eq]
      exact (Status.index_frozen z hy).1.symm
    · let j := (resample a M z x).index
      have hx : (resample a M z x).threshold ≤ j.val := Status.index_active z ha
      have hy : (resample a M z y).threshold ≤ j.val :=
        le_of_not_gt fun hlt => not_lt.mpr hx ((h.high_step M z j x y he).mpr hlt)
      have hc : G.common j x y := fun _ hlt => G.nested hlt.le he
      exact congrArg Status.index (h.sync_step M z j x y hc hx hy)

end Grid

end DSA.Reserve
