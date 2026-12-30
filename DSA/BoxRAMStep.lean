/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMWalkCost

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

open Box.Algorithm (Works empty sibling combineRows)
variable {F : Task}

theorem step_return (ht : Scope W n b s M j a X F)
    (hp : Pending B b s X F k m) (hv : PartialSolution X b s M F (k+1) v)
    (hy : Result B a (combined F X b s v) m) (hf : Frozen B m t)
    (hw : Complete X b s M (F.child X b s (F.gap X b s k)) w)
    (hr : Result B (a+(combined F X b s v).1.ordinary.length) w t) (hd : t 145 = 0)
    (I : Words) :
    Drive B I t (60*(F.jobs.length+1)) (Resume B b s M a X F k (m 137)) := by
  obtain ⟨hj,hl,hr',hk⟩ := joint_solution ht hv hw
  have hh := drive_return hp hy hf hr hd hl hr' hk I
  rw [combine_group] at hh
  refine hh.change le_rfl ?_
  exact fun _ _ ht => ⟨ht.1,ht.2.2,_,hj,ht.2.1⟩

theorem step_nonempty (ih : Walks B W n b s M d X l r I)
    (h : Params B W n b s X l r m)
    (ht : Scope W n b s M (d+1+1) a X F) (hp : Pending B b s X F (k+1) m)
    (hv : PartialSolution X b s M F (k+1) v)
    (hy : Result B a (combined F X b s v) m) (hk : k ≤ B) (hf : m 137 ≤ B)
    (hn : 0 < (F.gap X b s k).length) :
    Drive B I m (80*(F.jobs.length+1)+subtree W M (d+1) (F.gap X b s k).length)
      (Resume B b s M a X F k (m 137)) := by
  let z := (F.gap X b s k).length
  have hs := child_scope ht hv
  have he := drive_enter h ht hp hy hk hf rfl hn hs I
  have hc := node_allowance W M d hn
  refine he.thenDo (j:=openedCost W M d z + 60*(F.jobs.length+1)) (by unfold z;omega) ?_
  intro t gt ht'
  obtain ⟨⟨p,hp',hy',hf',hp₀⟩,ho⟩ := ht'
  have h' := h.next gt (by unfold zone;omega)
  have he' := walks_ptr ih h' hs ho hf'
  refine he'.thenDo (j:=60*(F.jobs.length+1)) le_rfl ?_
  intro u gu hu
  obtain ⟨w,hw,hr,hd,hu'⟩ := hu
  rw [← hp₀]
  exact step_return ht hp' hv hy' (hf'.back gu hu') hw hr hd I

def Smaller (B W n b s M d : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ) (I : Words) :=
  ∀ j, d = j+1 → Walks B W n b s M j X l r I

theorem step_gap (ih : Smaller B W n b s M d X l r I)
    (h : Params B W n b s X l r m)
    (ht : Scope W n b s M (d+1) a X F) (hp : Pending B b s X F (k+1) m)
    (hv : PartialSolution X b s M F (k+1) v)
    (hy : Result B a (combined F X b s v) m) (hk : k ≤ B) (hf : m 137 ≤ B) :
    Drive B I m (80*(F.jobs.length+1)+subtree W M d (F.gap X b s k).length)
      (Resume B b s M a X F k (m 137)) := by
  by_cases hz : F.gap X b s k = []
  · refine (drive_skip h ht hp hy hk hz I).change (by omega) ?_
    exact fun _ _ he => ⟨he.1,he.2.2,_,skip_solution hv hz,he.2.1⟩
  have hn := List.length_pos_iff.mpr hz
  cases d with
  | zero =>
    have hh : (F.gap X b s k).length < 2^0 := (child_scope ht hv).size
    rw [pow_zero] at hh
    omega
  | succ d => exact step_nonempty (ih d rfl) h ht hp hv hy hk hf hn

end DSA.RAM.UnitHeap
