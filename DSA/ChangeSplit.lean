/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeSlice

@[expose] public section

/-!
# Time windows for split requests

An index consists of a grid cell and the set of individual blockers
that have already finished. The hull of all positively charged
lifetimes with this index is free. Empty indices get empty windows.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


variable [Fintype ι] {W Z : ℝ}

structure Split (X : Instance ι) (S : Finset ι) (W H Z : ℝ) where
  height : 1 ≤ H
  cost : 0 ≤ Z
  width : 0 < W
  address : ι → ℝ
  bounds : ∀ i ∉ S, 0 ≤ address i ∧ address i + X.height i ≤ H
  big : ∀ i ∉ S, ∀ j ∉ S, i ≠ j → X.Meet i j →
    Separate (address i) (X.height i) (address j) (X.height j)
  keep : Finset ι
  subset : keep ⊆ S
  inside : ∀ i ∈ keep, 0 ≤ address i ∧ address i+X.height i + W ≤ H
  space : ∀ i ∈ keep, ∀ j ∈ keep, i ≠ j → X.Meet i j →
    Separate (address i) (X.height i) (address j) (X.height j)
  free : ∀ i ∈ keep, ∀ j ∉ S, X.Meet i j →
    address i + X.height i + W ≤ address j ∨ address j + X.height j + W ≤ address i
  lost : ∀ t, total X (active X (S \ keep) t) ≤ Z

namespace Split

variable (C : Split X S W H Z)


abbrev Label := Fin ⌊H/W⌋₊ × Finset ι

def blocks (j : ι) (b : ℕ) := j ∉ S ∧ ¬Separate (C.address j) (X.height j) (b*W) W

def key (b : ℕ) (i : ι) := univ.filter fun j => C.blocks j b ∧ X.stop j ≤ X.start i

def fiber (r : Label (ι := ι) (W := W) (H := H)) :=
  C.keep.filter fun i => C.key r.1 i = r.2 ∧ 0 < share X C.address W r.1 i

def window (r : Label (ι := ι) (W := W) (H := H)) : Window :=
  if hn : (C.fiber r).Nonempty then
    ⟨↑((C.fiber r).inf' hn X.start : ℚ),↑((C.fiber r).sup' hn X.stop : ℚ)⟩
  else ⟨0,0⟩

variable {r u : Label (ι := ι) (W := W) (H := H)} {t : ℚ}

theorem contains (hi : i ∈ C.fiber r) : Contains (C.window r) X i := by
  rw [window,dite_eq_left (show (C.fiber r).Nonempty from ⟨i,hi⟩)]
  exact ⟨Rat.cast_le.mpr (inf'_le _ hi),Rat.cast_le.mpr (le_sup' _ hi)⟩

theorem live (hr : (C.window r).live t) :
    ∃ hn : (C.fiber r).Nonempty, (C.fiber r).inf' hn X.start ≤ t ∧
      t < (C.fiber r).sup' hn X.stop := by
  unfold window at hr
  split at hr
  · rename_i hn
    exact ⟨hn,Rat.cast_le.mp hr.1,Rat.cast_lt.mp hr.2⟩
  · exact False.elim (hr.2.not_ge hr.1)

theorem passed (hr : (C.window r).live t) (hj : j ∈ r.2) :
    C.blocks j r.1 ∧ X.stop j ≤ t := by
  obtain ⟨hn,h₁,_⟩ := C.live hr
  obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' hn X.start
  rw [he] at h₁
  rw [← (mem_filter.mp hi).2.1] at hj
  exact ⟨(mem_filter.mp hj).2.1,(mem_filter.mp hj).2.2.trans h₁⟩

theorem ahead (hr : (C.window r).live t) (hb : C.blocks j r.1) (hj : j ∉ r.2) :
    t < X.start j := by
  obtain ⟨hn,_,h₂⟩ := C.live hr
  apply h₂.trans_le
  apply sup'_le
  intro i hi
  obtain ⟨hi,he,hp⟩ := mem_filter.mp hi
  rw [← he] at hj
  by_contra! h
  have hh : X.start i < X.stop j :=
    lt_of_not_ge fun hn => hj (mem_filter.mpr ⟨mem_univ _,hb,hn⟩)
  obtain ⟨hl,hu⟩ := share_pos C.width hp
  apply hb.2
  rcases C.free i hi j hb.1 ⟨hh,h⟩ with h'|h'
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem identical (he : r.1 = u.1) (hr : (C.window r).live t)
    (hu : (C.window u).live t) : r = u := by
  have step {a b : Label (ι := ι) (W := W) (H := H)}
      (ha : (C.window a).live t) (hb : (C.window b).live t) (e : a.1 = b.1) : a.2 ⊆ b.2 := by
    intro j hj
    by_contra hn
    obtain ⟨hj,hp⟩ := C.passed ha hj
    rw [e] at hj
    exact hp.not_gt ((C.ahead hb hj hn).trans (X.valid j))
  exact Prod.ext he (Subset.antisymm (step hr hu he) (step hu hr he.symm))

theorem unblocked (hj : j ∉ S) (ht : X.Active j t) (hr : (C.window r).live t) :
    Separate (C.address j) (X.height j) (r.1.val*W) W := by
  by_contra hn
  by_cases he : j ∈ r.2
  · exact ht.2.not_ge (C.passed hr he).2
  · exact ht.1.not_gt (C.ahead hr ⟨hj,hn⟩ he)

theorem apart (hne : r ≠ u) (hr : (C.window r).live t) (hu : (C.window u).live t) :
    Separate (r.1.val*W) W (u.1.val*W) W := by
  have h : r.1.val ≠ u.1.val := fun e => hne (C.identical (Fin.ext e) hr hu)
  have hh {a b : ℕ} (h : a < b) : a*W+W ≤ b*W := by
    have := mul_le_mul_of_nonneg_right
      (show (a:ℝ)+1 ≤ b by exact_mod_cast h) C.width.le
    linarith
  exact h.lt_or_gt.imp hh hh

include C in
omit [Fintype ι] in
theorem valid (r : Label (ι := ι) (W := W) (H := H)) :
    0 ≤ r.1.val*W ∧ r.1.val*W+W ≤ H := by
  have hw := C.width
  have ht := C.height
  have hl : (r.1.val:ℝ)+1 ≤ ⌊H/W⌋₊ := by exact_mod_cast r.1.isLt
  have hh := (le_div_iff₀ hw).mp (hl.trans (Nat.floor_le (by positivity)))
  exact ⟨by positivity,by linarith⟩

end Split
end
end DSA.Batch.Change
