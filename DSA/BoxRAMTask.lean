/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMBuffers

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (budget levels)
open Box.Fast (capacity split Invariant SplitSpec)
open Box.Algorithm (Output)
variable {M d : ℕ} {u' v w : Output ℕ} {f' : ℕ → ℕ} {A : Finset ℕ}

structure Task where
  jobs : List ℕ
  old : List ℕ
  color : ℕ → ℕ

namespace Task

def node (T : Task) (X : Instance ℕ) (b s : ℕ) :=
  split X b s T.old.toFinset T.color T.jobs

def prior (T : Task) (X : Instance ℕ) (b s : ℕ) :=
  codes X (levels (b*s*s)) T.jobs T.old

def inheritList (T : Task) (X : Instance ℕ) (b s : ℕ) :=
  T.old ++ arrivals X (T.node X b s).group.residual

def child (T : Task) (X : Instance ℕ) (b s : ℕ) (zs : List ℕ) : Task :=
  ⟨zs,T.inheritList X b s,(T.node X b s).color⟩

end Task

variable {T' : Task}

structure Scope (W n b s M d a : ℕ) (X : Instance ℕ) (T : Task) : Prop where
  bp : 0 < b
  sp : 0 < s
  inv : Invariant X (budget (b*s*s)) T.old.toFinset T.color T.jobs
  labels : Labels n T.jobs
  past : Labels n T.old
  nodup : T.jobs.Nodup
  old : T.old.Nodup
  size : T.jobs.length < 2^d
  limit : T.old.length + d*capacity (budget (b*s*s)) ≤ M
  room : 10 + 10*(T.jobs.length+T.old.length) ≤ W
  rows : M + 3*budget (b*s*s) ≤ W
  number : a+T.jobs.length ≤ W

namespace Scope

theorem spec (h : Scope W n b s M d a X T') :
    SplitSpec X b s (budget (b*s*s)) T'.old.toFinset T'.color T'.jobs (T'.node X b s) :=
  Box.Fast.split_spec h.bp h.sp rfl h.inv

theorem marks_fit (h : Scope W n b s M d a X T') :
    (marks X T'.jobs T'.old).length < 2^levels (b*s*s) :=
  h.spec.count.trans_lt (Box.marks_fit (Nat.mul_pos (Nat.mul_pos h.bp h.sp) h.sp))

theorem prior_length (h : Scope W n b s M d a X T') :
    (T'.prior X b s).length = (marks X T'.jobs T'.old).length :=
  (Dispatch.priority_perm h.marks_fit).length_eq

theorem distribute_eq (h : Scope W n b s M d a X T') :
    tailBatches X b s T'.jobs (T'.prior X b s) 1 (T'.prior X b s) = (T'.node X b s).group := by
  have hh : (marks X T'.jobs T'.old).Pairwise (· ≤ ·) := by
    rw [marks,Box.Algorithm.markers_eq]
    exact Box.marks_sorted _ _ _ _
  exact Dispatch.assigned_priority X b s hh h.marks_fit T'.jobs

theorem part_count (h : Scope W n b s M d a X T') :
    amount (T'.node X b s).group + (T'.node X b s).rest.length = T'.jobs.length := by
  rw [amount_correct h.spec.correct,← List.length_append]
  exact (List.filter_append_perm _ _).length_eq

theorem residual_count (h : Scope W n b s M d a X T') :
    (T'.node X b s).group.residual.length + (T'.node X b s).rest.length ≤ T'.jobs.length := by
  have hh := h.part_count
  unfold amount at hh
  omega

theorem residual_mem (h : Scope W n b s M d a X T') :
    ∀ i ∈ (T'.node X b s).group.residual, i ∈ T'.jobs :=
  fun _ hi => (List.mem_filter.mp (h.spec.correct.residual_mem hi)).1

theorem residual_nodup (h : Scope W n b s M d a X T') :
    (T'.node X b s).group.residual.Nodup :=
  (List.nodup_append.mp (h.spec.correct.perm.nodup_iff.mpr (h.nodup.filter _))).1

theorem next_old (h : Scope W n b s M d a X T') :
    (T'.inheritList X b s).Nodup := by
  rw [Task.inheritList,List.nodup_append]
  have hp := arrivals_perm X (T'.node X b s).group.residual
  refine ⟨h.old,hp.nodup_iff.mpr h.residual_nodup,?_⟩
  intro i hi j hj he
  subst j
  exact h.inv.fresh _ (h.residual_mem _ (hp.mem_iff.mp hj)) (List.mem_toFinset.mpr hi)

theorem next_size (T : Task) (X : Instance ℕ) (b s : ℕ) :
    (T.inheritList X b s).length = T.old.length + (T.node X b s).group.residual.length := by
  rw [Task.inheritList,List.length_append,(arrivals_perm X _).length_eq]

theorem finset_perm (h : xs.Perm ys) : xs.toFinset = ys.toFinset := by
  ext i
  simp [h.mem_iff]

theorem next_set (T : Task) (X : Instance ℕ) (b s : ℕ) :
    (T.inheritList X b s).toFinset = (T.node X b s).carry := by
  rw [Task.inheritList,List.toFinset_append,finset_perm (arrivals_perm X _)]
  rfl

theorem past_bound (h : Scope W n b s M d a X T') :
    ∀ i ∈ T'.old, T'.color i ≤ W := by
  intro i hi
  have hh := h.inv.rows.bound _ (List.mem_toFinset.mpr hi) _ (X.active_start i)
  have he : (Box.here X T'.old.toFinset (X.start i)).card ≤ T'.old.length :=
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
  have := h.limit
  have := h.rows
  omega

theorem next_limit (h : Scope W n b s M (d+1) a X T') :
    (T'.inheritList X b s).length + d*capacity (budget (b*s*s)) ≤ M := by
  have hh := h.limit
  rw [Nat.succ_mul d] at hh
  rw [next_size]
  have := h.spec.short
  omega

theorem next_bound (h : Scope W n b s M (d+1) a X T') :
    ∀ i ∈ (T'.node X b s).carry, (T'.node X b s).color i < M + 3*budget (b*s*s) := by
  intro i hi
  have hh := h.spec.low.bound i hi _ (X.active_start i)
  have he : (Box.here X (T'.node X b s).carry (X.start i)).card ≤ (T'.inheritList X b s).length := by
    rw [← next_set]
    exact (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
  have := h.next_limit
  omega

theorem next (h : Scope W n b s M (d+1) a X T')
    (hz : Box.Fast.Child X (T'.node X b s) zs) (hj : j+zs.length ≤ W) :
    Scope W n b s M d j X (T'.child X b s zs) := by
  obtain ⟨hi,hl⟩ := h.spec.next _ hz
  have hu : zs.Sublist T'.jobs := hz.1.trans List.filter_sublist
  have hp := arrivals_perm X (T'.node X b s).group.residual
  refine ⟨h.bp,h.sp,?_,h.labels.sublist hu,?_,h.nodup.sublist hu,h.next_old,?_,h.next_limit,?_,
    h.rows,hj⟩
  · simp only [Task.child,next_set]
    exact hi
  · exact h.past.append (fun i hi => h.labels _ (h.residual_mem _ (hp.mem_iff.mp hi)))
  · have hh := h.size
    rw [pow_succ] at hh
    change zs.length < _
    omega
  · simp only [Task.child,next_size]
    have := h.room
    have := h.residual_count
    have := hz.1.length_le
    omega

end Scope

end DSA.RAM.UnitHeap
