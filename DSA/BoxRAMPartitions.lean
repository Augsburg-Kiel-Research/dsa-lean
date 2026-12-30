/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMEnter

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
variable {T' : Task}

namespace Task
variable {F : Task}


def rank (F : Task) (X : Instance ℕ) (b s : ℕ) (i : ℕ) :=
  (Box.key (F.node X b s).marks (X.start i)).length

def handled (F : Task) (X : Instance ℕ) (b s k : ℕ) :=
  (F.node X b s).rest.filter fun i => decide (k ≤ F.rank X b s i)
def waiting (F : Task) (X : Instance ℕ) (b s k : ℕ) :=
  (F.node X b s).rest.filter fun i => decide (F.rank X b s i < k)

theorem initial_handled (F : Task) (X : Instance ℕ) (b s : ℕ) :
    F.handled X b s ((F.node X b s).marks.length+1) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr ?_
  intro i hi
  have hh : (F.node X b s).marks.length+1 ≤ F.rank X b s i :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  exact Nat.not_succ_le_self _ (hh.trans (List.length_filter_le _ _))

theorem final_handled (F : Task) (X : Instance ℕ) (b s : ℕ) :
    F.handled X b s 0 = (F.node X b s).rest :=
  List.filter_eq_self.mpr fun _ _ => decide_eq_true (Nat.zero_le _)

theorem partition (F : Task) (X : Instance ℕ) (b s k : ℕ) :
    ((F.handled X b s k) ++ F.waiting X b s k).Perm (F.node X b s).rest := by
  unfold handled waiting
  have hh : (fun i => decide (F.rank X b s i < k)) =
      (fun i => !(decide (k ≤ F.rank X b s i))) := by
    funext i
    rw [Bool.eq_iff_iff]
    simp
  rw [hh]
  exact List.filter_append_perm _ _

theorem handled_next (F : Task) (X : Instance ℕ) (b s k : ℕ) :
    (F.handled X b s (k+1) ++ F.gap X b s k).Perm (F.handled X b s k) := by
  let p := fun i => decide (k+1 ≤ F.rank X b s i)
  have he : (F.handled X b s k).filter p = F.handled X b s (k+1) := by
    unfold handled
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    simp [p];omega
  have hf : (F.handled X b s k).filter (fun i => !p i) = F.gap X b s k := by
    unfold handled gap
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    change ((!decide (k+1 ≤ F.rank X b s i)) && decide (k ≤ F.rank X b s i)) =
      decide (F.rank X b s i = k)
    rw [Bool.eq_iff_iff]
    simp
    omega
  rw [← he,← hf]
  exact List.filter_append_perm _ _

theorem waiting_next (F : Task) (X : Instance ℕ) (b s k : ℕ) :
    (F.gap X b s k).length + (F.waiting X b s k).length = (F.waiting X b s (k+1)).length := by
  have h₁ := (F.partition X b s k).length_eq
  have h₂ := (F.partition X b s (k+1)).length_eq
  have h₃ := (F.handled_next X b s k).length_eq
  rw [List.length_append] at h₁ h₂ h₃
  omega

theorem child_gap (F : Task) (X : Instance ℕ) (b s k : ℕ) :
    Box.Fast.Child X (F.node X b s) (F.gap X b s k) := by
  refine ⟨List.filter_sublist,?_⟩
  by_cases h : F.gap X b s k = []
  · exact ⟨[],by simp [h]⟩
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ h
  have he (i) (hi : i ∈ F.gap X b s k) : F.rank X b s i = k :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  exact ⟨_,fun i hi => Box.Fast.same_gap ((he i hi).trans (he j hj).symm)⟩

theorem disjoint (h : Scope W n b s M d a X F) (k : ℕ) :
    ∀ i ∈ F.handled X b s (k+1), ∀ j ∈ F.gap X b s k, ¬ X.Meet i j := by
  intro i hi j hj hij
  obtain ⟨t,hit,hjt⟩ := X.meet_iff.mp hij
  have hi' : k+1 ≤ F.rank X b s i := of_decide_eq_true (List.mem_filter.mp hi).2
  have hj' : F.rank X b s j = k := of_decide_eq_true (List.mem_filter.mp hj).2
  have he : F.rank X b s i = F.rank X b s j :=
    congrArg List.length ((h.spec.key_eq _ (List.mem_filter.mp hi).1 _ hit).symm.trans
      (h.spec.key_eq _ (List.mem_filter.mp hj).1 _ hjt))
  omega

end Task

end DSA.RAM.UnitHeap
