/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTrailOrder

@[expose] public section

namespace DSA.Join.BatchPair.SplitCode
open Batch Machine Copies

def queue (s : Code.Source) (b : Code.Object) :=
  if b.1.1 = 0 then s.2.2.getD ((List.range (s.2.2.length+1)).idxOf b.1.2) 0 else b.1.1 - 1

def init (v : Code.Numbers) (b : Code.Object) :=
  if b.2.2.2 ≤ threshold v then exponent v (rounded v b.2) else 0

def stages (s : Code.Source) (b : Code.Object) : List Job :=
  (List.range (init s.1 b)).map fun d => (queue s b, rounded s.1 b.2 / 2^(d+1),d+1)

def tasks (s : Code.Source) :=
  ((Code.objects s).flatMap (stages s)).dedup.mergeSort
    (fun a b => decide (a.2.1 ≤ b.2.1))

def caps (s : Code.Source) (ts : List Job) : Caps :=
  (Code.objects s).map fun b => (b.1,remaining ts (queue s b))

variable {n : ℕ} {Y : Instance (Fin n)} {p : Params} {r : Fin n → Fin p.Q}
    (hr : Compatible Y p r) {e g : Fin p.Q → ℕ} {ts : List Job} {a : Job}


theorem queue_eq (i : Code.Group hr) :
    queue (Code.source Y p r) (Code.encode hr i) = (tag (Code.queues hr) i).val := by
  cases i with
  | inl i =>
    change (if (0:ℕ) = 0 then (Code.source Y p r).2.2.getD
      ((List.range ((Code.source Y p r).2.2.length+1)).idxOf i.val.val) 0 else 0-1) = _
    have hl : i.val.val ≤ (Code.source Y p r).2.2.length := by
      simp [Code.source]
    rw [ite_eq_left rfl,capped hl]
    exact Code.label_eq Y p r i.val
  | inr i =>
    obtain ⟨q,j⟩ := i
    change (if q.val+1 = 0 then _ else q.val+1-1) = q.val
    simp

theorem init_eq (hc : Queue.Compatible Y r) (i : Code.Group hr) :
    init (Code.numbers p) (Code.encode hr i) = initial (Code.queues hr) (tag (Code.queues hr) i) := by
  rw [initial_eq _ hc]
  simp only [mem]
  rfl

theorem stages_mem (hc : Queue.Compatible Y r) (i : Code.Group hr) :
    a ∈ stages (Code.source Y p r) (Code.encode hr i) ↔
      ∃ d, 0 < d ∧ d ≤ initial (Code.queues hr) (tag (Code.queues hr) i) ∧
        a = job (upper (Code.queues hr)) (tag (Code.queues hr)) i d := by
  rw [stages,List.mem_map]
  have hv : (Code.source Y p r).1 = Code.numbers p := rfl
  have hh : rounded (Code.numbers p) (Code.encode hr i).2 =
      (upper (Code.queues hr)).height i := rfl
  simp only [List.mem_range,hv,init_eq hr hc,queue_eq hr,hh]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨d+1,Nat.succ_pos _,hd,rfl⟩
  · rintro ⟨_|d,hd,he,rfl⟩
    · contradiction
    exact ⟨d,he,rfl⟩

theorem tasks_trail (hc : Queue.Compatible Y r) :
    Trail (upper (Code.queues hr)) (tag (Code.queues hr))
      (initial (Code.queues hr)) (tasks (Code.source Y p r)) := by
  refine ⟨upper_compatible _ hc,fun _ => used _,?_,?_,?_⟩
  · have hs : (tasks (Code.source Y p r)).Pairwise (fun i j => decide (i.2.1 ≤ j.2.1) = true) := by
      apply List.pairwise_mergeSort
      · intro i j k
        simp only [decide_eq_true_eq]
        exact le_trans
      · intro i j
        simp [le_total]
    simpa using hs
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  · intro t
    rw [tasks,List.mem_mergeSort,List.mem_dedup,Code.objects_eq hr,List.flatMap_map,
      List.mem_flatMap]
    simp only [stages_mem hr hc]
    exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ =>
      ⟨i,(Code.queues hr).complete (fun _ => List.mem_finRange _) i,h⟩⟩

theorem caps_eq (h : Trail (upper (Code.queues hr)) (tag (Code.queues hr)) e ts) :
    caps (Code.source Y p r) ts = options hr e := by
  rw [caps,Code.objects_eq hr,List.map_map,options]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,queue_eq hr,h.count]
  rfl

end DSA.Join.BatchPair.SplitCode
