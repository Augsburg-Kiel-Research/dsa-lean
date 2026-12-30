/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplit
public import DSA.Integer
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# A slot shared by central requests

Each remaining lifetime is strictly to the left or to the right.
At the first slot of a right request, or the last elementary slot
of a left request, we see every intersecting central request and
every previously processed neighbor on that side.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] (X : Instance ι) (t : ℚ)

def side (r : Bool) : Finset ι :=
  univ.filter fun i => if r then t < X.start i else X.stop i ≤ t

def priority (r : Bool) (i : ι) := if r then X.start i else -X.stop i

noncomputable def sample (r : Bool) (i : ι) :=
  if r then X.start i else
    ((univ.filter fun j => X.start j < X.stop i).image X.start).max'
      ⟨X.start i,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,X.valid i⟩,rfl⟩⟩

variable {X t} {r : Bool} {i j : ι}

theorem left {t : ℚ} : i ∈ side X t false ↔ X.stop i ≤ t := by simp [side]
theorem right {t : ℚ} : i ∈ side X t true ↔ t < X.start i := by simp [side]

theorem outside (hi : i ∈ side X t r) : i ∉ X.live t := by
  intro h
  obtain ⟨ha,hb⟩ := X.mem_live.mp h
  cases r
  · exact hb.not_ge (left.mp hi)
  · exact ha.not_gt (right.mp hi)

theorem split (X : Instance ι) (t : ℚ) (i) :
    i ∈ X.live t ∨ i ∈ side X t false ∨ i ∈ side X t true := by
  rw [X.mem_live,Instance.Active,left,right]
  by_cases hs : X.start i ≤ t
  · by_cases ht : t < X.stop i
    · exact Or.inl ⟨hs,ht⟩
    · exact Or.inr (Or.inl (le_of_not_gt ht))
  · exact Or.inr (Or.inr (lt_of_not_ge hs))

theorem opposite (hi : i ∈ side X t false) (hj : j ∈ side X t true) : ¬X.Meet i j :=
  fun hm => hm.2.not_ge ((left.mp hi).trans (right.mp hj).le)

theorem before_last (hh : X.start j < X.stop i) : X.start j ≤ sample X false i := by
  simp only [sample,ite_false,Bool.false_eq_true]
  exact le_max' _ _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩)

theorem last_lt (X : Instance ι) (i) : sample X false i < X.stop i := by
  unfold sample
  simp only [Bool.false_eq_true,↓reduceIte]
  generalize_proofs hp
  obtain ⟨j,hj,he⟩ := mem_image.mp (max'_mem _ hp)
  exact he.symm.trans_lt (mem_filter.mp hj).2

theorem seen (X : Instance ι) (r : Bool) (i) : X.Active i (sample X r i) := by
  cases r
  · exact ⟨before_last (X.valid i),last_lt _ _⟩
  · exact X.active_start i

theorem earlier (hm : X.Meet i j) (hp : priority X r j ≤ priority X r i) :
    X.Active j (sample X r i) := by
  cases r
  · have hh : X.stop i ≤ X.stop j := by simpa [priority] using hp
    exact ⟨before_last hm.2,(last_lt X i).trans_le hh⟩
  · exact ⟨hp,hm.1⟩

theorem central (hi : i ∈ side X t r) (hj : j ∈ X.live t) (hm : X.Meet i j) :
    X.Active j (sample X r i) := by
  apply earlier hm
  obtain ⟨ha,hb⟩ := X.mem_live.mp hj
  cases r
  · simpa [priority] using ((left.mp hi).trans hb.le)
  · exact ha.trans (right.mp hi).le

def mass (X : Instance ι) (S : Finset ι) := ∑ i ∈ S, X.height i

def present (X : Instance ι) (S : Finset ι) (x : ℚ) := S.filter fun i => X.Active i x

theorem side_load {B : ℚ} (hs : ∀ i ∈ side X t r, X.height i = B) (x : ℚ) :
    (present X (side X t r) x).card * B + mass X (present X (X.live t) x) ≤ X.peak := by
  let L := present X (side X t r) x
  let C := present X (X.live t) x
  have hd : Disjoint L C := disjoint_left.mpr
    (fun _ hl hc => outside (mem_filter.mp hl).1 (mem_filter.mp hc).1)
  have hu : L ∪ C ⊆ X.live x := by
    intro i hi
    rcases mem_union.mp hi with hi|hi <;> exact X.mem_live.mpr (mem_filter.mp hi).2
  have hh := (sum_le_sum_of_subset_of_nonneg (f := X.height) hu
    (fun i _ _ => (X.pos i).le)).trans (X.load_le_peak x)
  rw [sum_union hd,sum_congr (s₂ := L) rfl (fun i hi => hs i (mem_filter.mp hi).1),
    sum_const,nsmul_eq_mul] at hh
  exact hh

end DSA.Join.Pivot
