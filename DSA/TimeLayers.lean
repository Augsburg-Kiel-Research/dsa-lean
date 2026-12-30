/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeTree

@[expose] public section

/-!
# All levels of the time partition

The comparison depends on one common choice of marks at each node.
Children with no surviving requests still belong to the next level.
The auxiliary level at depth p certifies exhaustion.
-/
namespace DSA.Time
open Finset

structure Node (ι : Type) where
  times : Finset ℚ
  jobs : Finset ι

variable {ι : Type} (X : Instance ι) (α a : ℚ)

noncomputable def marks (U : Node ι) := (mark X U.jobs α U.times).choose

theorem marked (U : Node ι) : Marked X U.jobs α U.times (marks X α U) :=
  (mark X U.jobs α U.times).choose_spec

noncomputable def branch (U : Node ι) (s : ℚ) (k : ℕ) : Node ι :=
  let V := slots X U.jobs U.times (marks X α U) a s k
  ⟨V, inheritJobs X U.jobs U.times V⟩

noncomputable def children (U : Node ι) : Finset (Node ι) := by
  classical
  exact ((marks X α U).biUnion fun s =>
    U.times.image fun t => branch X α a U s
      (part X (longs X U.jobs U.times (marks X α U) s) a t)).filter
        fun V => V.times.Nonempty

noncomputable def level (R : Node ι) : ℕ → Finset (Node ι) := by
  classical
  exact Nat.rec {R} fun _ prev => prev.biUnion (children X α a)

variable {X α a} {U V W R : Node ι} {s t : ℚ} {k d : ℕ} {i : ι}

theorem mem_children : V ∈ children X α a U ↔
    V.times.Nonempty ∧ ∃ s k, V = branch X α a U s k := by
  classical
  rw [children, mem_filter, and_comm]
  apply and_congr_right
  rintro ⟨t,ht⟩
  constructor
  · intro hm
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hm
    obtain ⟨u,_,rfl⟩ := mem_image.mp hs
    exact ⟨s,_,rfl⟩
  · rintro ⟨s,k,rfl⟩
    obtain ⟨hu,hs,_,he⟩ := (mem_slots X).mp ht
    apply mem_biUnion.mpr
    exact ⟨s,hs.1,mem_image.mpr ⟨t,hu,congrArg (branch X α a U s) he⟩⟩

theorem child_step (h : V ∈ children X α a U) : Step X α U.times U.jobs V.times V.jobs := by
  obtain ⟨s,k,rfl⟩ := (mem_children.mp h).2
  exact (marked X α U).step a s k

theorem child_jobs (h : V ∈ children X α a U) :
    i ∈ V.jobs ↔ i ∈ U.jobs ∧ X.start i ∈ V.times ∧
      ∀ t ∈ U.times, X.Active i t → t ∈ V.times := by
  obtain ⟨s,k,rfl⟩ := (mem_children.mp h).2
  exact mem_inherit X

theorem child_containing (ht : t ∈ U.times) (hn : t ∉ marks X α U) (a : ℚ) :
    ∃ V ∈ children X α a U, t ∈ V.times := by
  obtain ⟨s,k,h⟩ := ((marked X α U).partition a ht).resolve_left hn
  exact ⟨branch X α a U s k,mem_children.mpr ⟨⟨t,h⟩,s,k,rfl⟩,h⟩

theorem child_unique (hv : V ∈ children X α a U) (hw : W ∈ children X α a U)
    (ht : t ∈ V.times) (ht' : t ∈ W.times) : V = W := by
  obtain ⟨s,k,rfl⟩ := (mem_children.mp hv).2
  obtain ⟨r,l,rfl⟩ := (mem_children.mp hw).2
  obtain ⟨rfl,rfl⟩ := slots_unique ht ht'
  rfl

theorem level_start : U ∈ level X α a R 0 ↔ U = R := by
  classical
  exact mem_singleton

theorem level_next : V ∈ level X α a R (d+1) ↔
    ∃ U ∈ level X α a R d, V ∈ children X α a U := by
  classical
  exact mem_biUnion

theorem level_path (h : U ∈ level X α a R d) :
    Path X α R.times R.jobs d U.times U.jobs := by
  induction d generalizing U with
  | zero =>
    rw [level_start.mp h]
    exact .start
  | succ d ih =>
    obtain ⟨V,hv,h⟩ := level_next.mp h
    exact .child (ih hv) (child_step h)

theorem level_unique (hu : U ∈ level X α a R d) (hv : V ∈ level X α a R d)
    (ht : t ∈ U.times) (ht' : t ∈ V.times) : U = V := by
  induction d generalizing U V with
  | zero => exact (level_start.mp hu).trans (level_start.mp hv).symm
  | succ d ih =>
    obtain ⟨P,hp,hu⟩ := level_next.mp hu
    obtain ⟨Q,hq,hv⟩ := level_next.mp hv
    obtain rfl := ih hp hq ((child_step hu).times ht) ((child_step hv).times ht')
    exact child_unique hu hv ht ht'

theorem level_inside (root : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (hu : U ∈ level X α a R d) (hi : i ∈ U.jobs) : X.start i ∈ U.times := by
  cases d with
  | zero =>
    obtain rfl := level_start.mp hu
    exact root i hi
  | succ d =>
    obtain ⟨V,_,h⟩ := level_next.mp hu
    exact ((child_jobs h).mp hi).2.1

theorem exhausted {p : ℕ} (hp : 0 < p) (cap : ∀ t, load X R.jobs t ≤ 1)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (hu : U ∈ level X (1/p) a R p) : U.jobs = ∅ :=
  (level_path hu).exhausted hp cap fun i hi =>
    ⟨X.start i,level_inside root hu hi,X.active_start i⟩

end DSA.Time
