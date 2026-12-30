/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeDepth

@[expose] public section

/-!
# The time tree

Child labels are pairs of a mark and a variation index. We keep all
nonempty children, including children to which no requests pass. Only
the analysis uses this tree. Its choice of marks need not be computed
by the search.
-/
namespace DSA.Time
open Finset
variable {ι : Type} (X : Instance ι)

/-- Actual long jobs touching one unit. -/
noncomputable def longs (A : Finset ι) (S M : Finset ℚ) (s : ℚ) : Finset ι := by
  classical
  exact A.filter fun i => Long X M i ∧ ∃ t ∈ S, InUnit M s t ∧ X.Active i t

@[simp] theorem mem_longs {A : Finset ι} {S M : Finset ℚ} {s : ℚ} {i : ι} :
    i ∈ longs X A S M s ↔ i ∈ A ∧ Long X M i ∧ ∃ t ∈ S, InUnit M s t ∧ X.Active i t := by
  classical
  simp [longs]

/-- Every gap is subdivided by the accumulated variation of its long jobs. -/
noncomputable def slots (A : Finset ι) (S M : Finset ℚ) (a s : ℚ) (k : ℕ) : Finset ℚ := by
  classical
  exact S.filter fun t => InUnit M s t ∧ s < t ∧ part X (longs X A S M s) a t = k

@[simp] theorem mem_slots {A : Finset ι} {S M : Finset ℚ} {s a t : ℚ} {k : ℕ} :
    t ∈ slots X A S M a s k ↔
      t ∈ S ∧ InUnit M s t ∧ s < t ∧ part X (longs X A S M s) a t = k := by
  classical
  simp [slots]

/-- Child jobs are determined by containment, including their left endpoint. -/
noncomputable def inheritJobs (A : Finset ι) (S V : Finset ℚ) : Finset ι := by
  classical
  exact A.filter fun i => X.start i ∈ V ∧ ∀ t ∈ S, X.Active i t → t ∈ V

@[simp] theorem mem_inherit {A : Finset ι} {S V : Finset ℚ} {i : ι} :
    i ∈ inheritJobs X A S V ↔ i ∈ A ∧ X.start i ∈ V ∧ ∀ t ∈ S, X.Active i t → t ∈ V := by
  classical
  simp [inheritJobs]

variable {X} {A : Finset ι} {S M : Finset ℚ} {α a s t u : ℚ} {k l : ℕ}

theorem slots_nomark (ht : t ∈ slots X A S M a s k) : t ∉ M := by
  obtain ⟨_,hu,hs,_⟩ := (mem_slots X).mp ht
  exact fun h => (hu.2.2 t h hs).false

theorem slots_unique {r : ℚ} (ht : t ∈ slots X A S M a s k)
    (ht' : t ∈ slots X A S M a r l) : s = r ∧ k = l := by
  obtain ⟨_,hu,_,he⟩ := (mem_slots X).mp ht
  obtain ⟨_,hv,_,he'⟩ := (mem_slots X).mp ht'
  obtain rfl := hu.unique hv
  exact ⟨rfl,he.symm.trans he'⟩

theorem slots_convex (ha : 0 < a) {v : ℚ} (ht : t ∈ slots X A S M a s k)
    (hv : v ∈ slots X A S M a s k) (hu : u ∈ S) (hle : t ≤ u) (hge : u ≤ v) :
    u ∈ slots X A S M a s k := by
  obtain ⟨_,h₁,hs,he⟩ := (mem_slots X).mp ht
  obtain ⟨_,h₂,_,he'⟩ := (mem_slots X).mp hv
  refine (mem_slots X).mpr ⟨hu, ⟨h₁.1, h₁.2.1.trans hle, fun r hr hsr =>
    hge.trans_lt (h₂.2.2 r hr hsr)⟩, hs.trans_le hle, ?_⟩
  exact le_antisymm ((part_mono X _ ha hge).trans he'.le)
    (he.ge.trans (part_mono X _ ha hle))

theorem Marked.partition (h : Marked X A α S M) (a : ℚ) (ht : t ∈ S) :
    t ∈ M ∨ ∃ s k, t ∈ slots X A S M a s k := by
  obtain ⟨s,hu,_⟩ := h.cover t ht
  rcases hu.2.1.eq_or_lt with he | hl
  · exact Or.inl (he ▸ hu.1)
  · exact Or.inr ⟨s, _, (mem_slots X).mpr ⟨ht,hu,hl,rfl⟩⟩

theorem Marked.step (h : Marked X A α S M) (a s : ℚ) (k : ℕ) :
    let V := slots X A S M a s k
    Step X α S A V (inheritJobs X A S V) := by
  refine ⟨fun _ ht => ((mem_slots X).mp ht).1,
    fun _ hi => ((mem_inherit X).mp hi).1, M, h, fun _ ht => slots_nomark ht, ?_⟩
  intro i hi m hm hact
  exact slots_nomark (((mem_inherit X).mp hi).2.2 m (h.subset hm) hact) hm

theorem Marked.longs_le (h : Marked X A α S M) (ha : 0 < α) (s : ℚ) :
    width X (longs X A S M s) ≤ 2*α := by
  apply h.long_width ha s _ (fun _ hi => ((mem_longs X).mp hi).1)
    (fun _ hi => ((mem_longs X).mp hi).2.1)
  intro i hi
  obtain ⟨t,_,hu,hact⟩ := ((mem_longs X).mp hi).2.2
  exact ⟨t,hu,hact⟩

end DSA.Time
