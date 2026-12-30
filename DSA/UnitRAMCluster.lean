/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMDual

@[expose] public section

/-!
# Fast median-of-marks recursion

A common-slot cohort computes both extreme prefixes and prepares
the two cursors for all its remaining strips. The bounds add over
the two subtrees because their lists are disjoint.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}
variable [DecidableEq ι]

structure Cluster (ι : Type) where
  group : Cohort ι
  scans : ℕ
  reads : ℕ
  writes : ℕ

def cohortFast (X : Instance ι) (b s : ℕ) (xs : List ι) : Cluster ι :=
  let m := b*s*s
  let ys := (byStart X).sort xs
  let zs := (byStop X).sort (ys.drop m)
  let rest := zs.drop m
  let w := alternate b s rest.length (startOrder X) (endOrder X) liveAll
    ((byStart X).sort rest) rest
  ⟨⟨ys.take m ++ zs.take m,w.boxes⟩,0,w.reads,w.writes⟩

theorem cohortFast_spec (X : Instance ι) (b s : ℕ) (hd : xs.Nodup) :
    let w := cohortFast X b s xs
    w.group = cohort X b s xs ∧ w.reads ≤ 2*xs.length ∧ w.writes ≤ xs.length := by
  obtain ⟨he,hc⟩ := alternating_spec X b s hd
  refine ⟨?_,hc⟩
  change Cohort.mk (cohort X b s xs).residual (alternating X b s xs).boxes = _
  rw [he]

def combine (n : ℕ) (a l r : Cluster ι) : Cluster ι :=
  ⟨a.group.join (l.group.join r.group), n+l.scans+r.scans,
    a.reads+l.reads+r.reads,a.writes+l.writes+r.writes⟩

def cluster (X : Instance ι) (b s : ℕ) : ℕ → List ℚ → List ι → Cluster ι
  | 0, _, _ => ⟨⟨[],[]⟩,0,0,0⟩
  | n+1, ms, jobs =>
    match ms.drop (ms.length/2) with
    | [] => ⟨⟨[],[]⟩,0,0,0⟩
    | m::rs =>
      let remaining := jobs.filter (fun i => !(active X m i))
      let lower := cluster X b s n (ms.take (ms.length/2)) (remaining.filter (before X m))
      let upper := cluster X b s n rs (remaining.filter (fun i => !(before X m i)))
      combine jobs.length (cohortFast X b s (jobs.filter (active X m))) lower upper

theorem cluster_spec (X : Instance ι) (b s n : ℕ) (ms : List ℚ) (hd : xs.Nodup) :
    let w := cluster X b s n ms xs
    w.group = balanced X b s n ms xs ∧ w.scans ≤ n*xs.length ∧
      w.reads ≤ 2*xs.length ∧ w.writes ≤ xs.length := by
  induction n generalizing xs ms with
  | zero => simp [cluster,balanced]
  | succ n ih =>
    rw [cluster,balanced]
    cases he : ms.drop (ms.length/2) with
    | nil => simp
    | cons m rs =>
      let p := active X m
      let yes := xs.filter p
      let rest := xs.filter (fun i => !p i)
      let f := before X m
      let lo := rest.filter f
      let hi := rest.filter (fun i => !f i)
      let ls := ms.take (ms.length/2)
      have hr : rest.Nodup := hd.filter _
      obtain ⟨ha,hb,hc⟩ := cohortFast_spec X b s (xs:=yes) (hd.filter _)
      obtain ⟨hl,hl',hlr,hlw⟩ := ih ls (xs:=lo) (hr.filter _)
      obtain ⟨hh,hh',hhr,hhw⟩ := ih rs (xs:=hi) (hr.filter _)
      have hlen : yes.length + (lo.length + hi.length) = xs.length := by
        have h₁ : lo.length + hi.length = rest.length := by
          rw [← List.length_append]
          exact (List.filter_append_perm f _).length_eq
        rw [h₁,← List.length_append]
        exact (List.filter_append_perm p _).length_eq
      have hmul := Nat.mul_le_mul_left n (show lo.length + hi.length ≤ xs.length by omega)
      rw [mul_add] at hmul
      dsimp only [combine]
      rw [ha,hl,hh,Nat.succ_mul]
      unfold lo hi ls yes rest f p at *
      exact ⟨rfl,by omega,by omega,by omega⟩

end DSA.Box.Fast
