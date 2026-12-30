/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchStack

@[expose] public section

/-!
# From a queue label on each small job to a family of batches

Labels of larger requests are irrelevant. A label whose requests are
all large leads to the empty queue.
-/
namespace DSA.Batch
open Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Instance ι} {p : Params}

structure Queues (X : Instance ι) (p : Params) (κ : Type) [Fintype κ] where
  tag : ι → κ
  line : κ → Sequence X p
  mem : ∀ i q, i ∈ (line q).xs ↔ i ∈ small p X ∧ tag i = q
  bound : Fintype.card κ ≤ p.Q

def Compatible (X : Instance ι) (p : Params) (tag : ι → κ) :=
  ∀ i ∈ small p X, ∀ j ∈ small p X, tag i = tag j →
    X.height i = X.height j ∧ (X.start i < X.start j → X.stop i ≤ X.stop j)

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem compatible_of_all {tag : ι → κ} (h : Queue.Compatible X tag) :
    Compatible X p tag := fun i _ j _ => h i j

namespace Queues

def make (tag : ι → κ) (ht : Compatible X p tag) (hb : Fintype.card κ ≤ p.Q)
    (xs : List ι) (hn : xs.Nodup) (hc : ∀ i, i ∈ xs) : Queues X p κ := by
  let ys (q : κ) := xs.filter fun i => decide (i ∈ small p X ∧ tag i = q)
  let zs (q : κ) := Queue.order X (ys q)
  have he (i : ι) (q : κ) : i ∈ zs q ↔ i ∈ small p X ∧ tag i = q := by
    rw [show zs q = Queue.order X (ys q) from rfl,(Queue.order_perm _ _).mem_iff]
    simp [ys,hc i]
  refine ⟨tag,fun q => ⟨zs q,(Queue.order_perm _ _).nodup_iff.mpr (hn.filter _),?_,?_⟩,he,hb⟩
  · have hs : List.Pairwise (Queue.before X) (zs q) := by
      refine List.Pairwise.imp (R := fun i j => decide (Queue.before X i j) = true)
        (fun {_ _} h => of_decide_eq_true h) (List.pairwise_mergeSort ?_ ?_ (ys q))
      · intro i j k h g
        exact decide_eq_true (Queue.before_trans (of_decide_eq_true h) (of_decide_eq_true g))
      · intro i j
        simp [Queue.before_total X i j]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    obtain ⟨hi',ti⟩ := (he _ q).mp (List.getElem_mem hi)
    obtain ⟨hj',tj⟩ := (he _ q).mp (List.getElem_mem hj)
    obtain ⟨hw,hf⟩ := ht _ hi' _ hj' (ti.trans tj.symm)
    rcases List.pairwise_iff_getElem.mp hs i j hi hj hij with h|⟨a,b⟩
    · exact ⟨h.le,hf h,hw⟩
    · exact ⟨a.le,b,hw⟩
  · exact fun i hi => (mem_filter.mp ((he i q).mp hi).1).2

variable (R : Queues X p κ)

def family : Family X (small p X) p.a p.V κ where
  n q := (R.line q).pieces.count
  sub q := (R.line q).xs.toFinset
  subset q i hi := ((R.mem i q).mp (List.mem_toFinset.mp hi)).1
  dis q r hn := disjoint_left.mpr fun i hi hr => hn
    (((R.mem i q).mp (List.mem_toFinset.mp hi)).2.symm.trans
      ((R.mem i r).mp (List.mem_toFinset.mp hr)).2)
  hull q := (R.line q).hull
  members q := (R.line q).members
  weight q := (R.line q).v
  lines q := (R.line q).line
  upper q := Rat.cast_le.mpr (R.line q).weight.2
  lower q := by
    have hh := mul_le_mul_of_nonneg_left (R.line q).weight.1
      (show 0 ≤ 1+p.a by linarith [p.pos])
    simpa [Params.V] using (Rat.cast_le (K := ℝ)).mpr hh
  height _ _ := rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem included (i : ι) (hi : i ∈ small p X) : i ∈ (R.line (R.tag i)).xs :=
  (R.mem i _).mpr ⟨hi,rfl⟩

def owner (i : ι) : R.family.Object :=
  if hi : i ∈ small p X then
    .inr ⟨R.tag i,(R.line (R.tag i)).owner i (R.included i hi)⟩
  else .inl ⟨i,hi⟩

def bottom (i : ι) : ℚ :=
  if hi : i ∈ small p X then (R.line (R.tag i)).bottom i (R.included i hi) else 0


omit [DecidableEq κ] in
theorem apart (i j : ι) (q r : κ) (hi : i ∈ (R.line q).xs) (hj : j ∈ (R.line r).xs)
    (hn : i ≠ j) (he : (⟨q,(R.line q).owner i hi⟩ : R.family.Label) =
      ⟨r,(R.line r).owner j hj⟩) :
    (R.line q).bottom i hi + X.height i ≤ (R.line r).bottom j hj ∨
    (R.line r).bottom j hj + X.height j ≤ (R.line q).bottom i hi := by
  have ht : q = r := congrArg Sigma.fst he
  subst r
  exact (R.line q).separate _ _ _ _ hn (eq_of_heq (Sigma.mk.inj he).2)

omit [DecidableEq κ] in
theorem expansion : Sweep.Expansion X R.family.objects 1 R.owner R.bottom := by
  refine ⟨zero_le_one,?_,?_,?_⟩
  · intro i t ht
    unfold owner
    split
    · exact (R.line (R.tag i)).present _ _ _ ht
    · exact ht
  · intro i
    rw [one_mul]
    unfold bottom owner
    split
    · exact (R.line (R.tag i)).fits _ _
    · exact ⟨le_rfl,by rw [zero_add]; exact le_rfl⟩
  · intro i j hn _ he
    unfold owner at he
    unfold bottom
    split at he <;> split at he
    · rename_i hi hj
      rw [dite_eq_left hi,dite_eq_left hj]
      exact R.apart i j _ _ _ _ hn (Sum.inr.inj he)
    · contradiction
    · contradiction
    · exact (hn (congrArg Subtype.val (Sum.inl.inj he))).elim

end Queues
end DSA.Batch
