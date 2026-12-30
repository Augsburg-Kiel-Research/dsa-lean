/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveNeighborhood

/-!
# Immediate neighbors of an internal gap

The predecessor of the first atom and successor of the last atom
determine two entire fine cells. Away from the parent boundaries both
exist and belong to the same parent cell as the gap.
-/

@[expose] public section

namespace DSA.Reserve.Mesh

open Finset Parameters

variable {D : ℕ} {M : Mesh D} {s : Finset M.Atom} {i : Fin D} {x l r : M.Atom}

structure Bracket (s : Finset M.Atom) (l r : M.Atom) : Prop where
  left : ∀ a ∈ s, l < a
  right : ∀ a ∈ s, a < r
  full : ∀ a, l < a → a < r → a ∈ s

theorem bracket_exists (hs : interval s) (hsize : s.card ≤ M.radius i)
    (hx : x ∈ s) (hi : x ∉ M.boundaries i) :
    ∃ l r, Bracket s l r ∧ x.val ≤ l.val + M.radius i ∧ r.val ≤ x.val + M.radius i := by
  let ne : s.Nonempty := ⟨x,hx⟩
  let a := s.min' ne
  let b := s.max' ne
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have h₁ := M.interval_count hs ha hx
  have h₂ := M.interval_count hs hx hb
  obtain ⟨hl,hr⟩ := M.interior hi
  have hle : (M.index i.val x + 1) * M.block i.val ≤ M.n := by
    apply le_trans _ (M.split i.val).le
    exact Nat.mul_le_mul_right _ (M.index_lt i.val x)
  let l : M.Atom := ⟨a.val-1,by omega⟩
  let r : M.Atom := ⟨b.val+1,by omega⟩
  have el : l.val + 1 = a.val := by simp only [l]; omega
  have er : b.val + 1 = r.val := rfl
  refine ⟨l,r,⟨?_,?_,?_⟩,by omega,by omega⟩
  · intro z hz
    have h : a ≤ z := min'_le _ _ hz
    exact lt_of_lt_of_le (Fin.lt_def.mpr (Nat.lt_of_succ_le el.le)) h
  · intro z hz
    have h : z ≤ b := le_max' _ _ hz
    exact lt_of_le_of_lt h (Fin.lt_def.mpr (Nat.lt_of_succ_le er.le))
  · intro z h₃ h₄
    exact hs ha hb (Fin.le_def.mpr (el.ge.trans (Fin.lt_def.mp h₃)))
      (Fin.le_def.mpr (Nat.le_of_lt_succ ((Fin.lt_def.mp h₄).trans_eq er.symm)))

namespace Bracket

variable (h : Bracket s l r)

include h in
theorem occupied {R : Row M.Atom} {j : ℕ} (hg : R.Gap j s) :
    R.occupied j l ∧ R.occupied j r := by
  have left (a : M.Atom) (ha : a ∈ insert l s) : l ≤ a ∧ a < r := by
    rcases mem_insert.mp ha with rfl | ha
    · obtain ⟨w,hw⟩ := hg.nonempty
      exact ⟨le_rfl,(h.left w hw).trans (h.right w hw)⟩
    exact ⟨(h.left a ha).le,h.right a ha⟩
  have right (a : M.Atom) (ha : a ∈ insert r s) : l < a ∧ a ≤ r := by
    rcases mem_insert.mp ha with rfl | ha
    · obtain ⟨w,hw⟩ := hg.nonempty
      exact ⟨(h.left w hw).trans (h.right w hw),le_rfl⟩
    exact ⟨h.left a ha,(h.right a ha).le⟩
  obtain ⟨w,hw⟩ := hg.nonempty
  constructor
  · by_contra hn
    have hint : interval (insert l s) := by
      intro a b c ha hc hab hbc
      rcases ((left a ha).1.trans hab).eq_or_lt with he | h₁
      · exact mem_insert.mpr (Or.inl he.symm)
      exact mem_insert.mpr (Or.inr (h.full _ h₁ (hbc.trans_lt (left c hc).2)))
    have hfree : R.free j (insert l s) := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hn
      · exact hg.free a ha
    have hl := hg.maximal _ hint hfree ⟨w,hw,mem_insert_of_mem hw⟩ (mem_insert_self _ _)
    exact (h.left _ hl).false
  · by_contra hn
    have hint : interval (insert r s) := by
      intro a b c ha hc hab hbc
      rcases (hbc.trans (right c hc).2).eq_or_lt with he | h₁
      · exact mem_insert.mpr (Or.inl he)
      exact mem_insert.mpr (Or.inr (h.full _ ((right a ha).1.trans_le hab) h₁))
    have hfree : R.free j (insert r s) := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hn
      · exact hg.free a ha
    have hr := hg.maximal _ hint hfree ⟨w,hw,mem_insert_of_mem hw⟩ (mem_insert_self _ _)
    exact (h.right _ hr).false

include h in
theorem span (j : ℕ) (hne : s.Nonempty) :
    interval (s ∪ M.fiber j (M.index j l) ∪ M.fiber j (M.index j r)) := by
  obtain ⟨z,hz⟩ := hne
  have hlr := (h.left _ hz).trans (h.right _ hz)
  intro a b c ha hc hab hbc
  rcases le_or_gt b l with hb | hb
  · apply mem_union_left
    apply mem_union_right
    apply M.mem_fiber.mpr
    apply le_antisymm (M.index_mono j hb)
    apply le_trans _ (M.index_mono _ hab)
    rcases mem_union.mp ha with ha | ha
    · rcases mem_union.mp ha with ha | ha
      · exact M.index_mono _ (h.left _ ha).le
      · exact (M.mem_fiber.mp ha).ge
    · rw [M.mem_fiber.mp ha]
      exact M.index_mono _ hlr.le
  rcases le_or_gt r b with hr | hr
  · apply mem_union_right
    apply M.mem_fiber.mpr
    apply le_antisymm _ (M.index_mono j hr)
    apply le_trans (M.index_mono _ hbc)
    rcases mem_union.mp hc with hc | hc
    · rcases mem_union.mp hc with hc | hc
      · exact M.index_mono _ (h.right _ hc).le
      · rw [M.mem_fiber.mp hc]
        exact M.index_mono _ hlr.le
    · exact (M.mem_fiber.mp hc).le
  exact mem_union_left _ (mem_union_left _ (h.full _ hb hr))

end Bracket

end DSA.Reserve.Mesh
