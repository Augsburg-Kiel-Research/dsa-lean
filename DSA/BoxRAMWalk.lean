/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMStep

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

theorem walk_gaps (ih : Smaller B W n b s M d X l r I)
    (h : Params B W n b s X l r m)
    (ht : Scope W n b s M (d+1) a X F) (hp : Pending B b s X F k m)
    (hv : PartialSolution X b s M F k v)
    (hy : Result B a (combined F X b s v) m) (hk : k ≤ B) (hf : m 137 ≤ B) :
    Drive B I m (cursorCost W M d F.jobs.length k (F.waiting X b s k).length)
      (Finished B b s M a X F (m 137)) := by
  induction k generalizing m v with
  | zero =>
    exact Drive.stay ⟨_,final_solution ht hv,hy,hp.gaps,rfl⟩
  | succ k ind =>
    have he := step_gap ih h ht hp hv hy (by omega) hf
    let j := cursorCost W M d F.jobs.length k (F.waiting X b s k).length
    have hc := cursor_step W M d F.jobs.length k (F.waiting X b s k).length (F.gap X b s k).length
    rw [F.waiting_next X b s k] at hc
    refine he.thenDo (j:=j) hc.le ?_
    intro t gt ht'
    obtain ⟨hp',he',v',hv',hy'⟩ := ht'
    rw [← he']
    exact ind (h.next gt (by unfold zone;omega)) hp' hv' hy' (by omega) (by omega)

theorem walk_open (ih : Smaller B W n b s M d X l r I) :
    Walks B W n b s M d X l r I := by
  intro F m a h ht ho hf
  obtain ⟨hp,hy⟩ := ho
  have hh : (F.node X b s).marks.length ≤ 1+2*F.old.length :=
    marks_length h.ranked F.jobs F.old
  have hk : (F.node X b s).marks.length+1 ≤ B := by
    have := ht.room
    have := h.space
    omega
  rw [← combined_empty] at hy
  exact (walk_gaps ih h ht hp (initial_solution ht) hy hk hf).change
    (cursor_allowance ht h.ranked) (fun _ _ h => h)

theorem walk_all (B W n b s M d : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ) (I : Words) :
    Walks B W n b s M d X l r I := by
  induction d with
  | zero => exact walk_open (fun j hj => by omega)
  | succ d ih =>
    apply walk_open
    intro j hj
    have he : j = d := by omega
    subst j
    exact @ih

def solve := openNode ▷ walk

theorem solve_spec (h : Params B W n b s X l r m)
    (ht : Scope W n b s M d a X F) (hn : 0 < F.jobs.length)
    (hx : Vector m 140 F.jobs) (hy : Pair B 141 139 F.old F.color m)
    (ha : m 160 = a) (hf : m 137 = 0) (I : Words) :
    Produces B I solve m (subtree W M d F.jobs.length+1) (zone 137 172)
      (Finished B b s M a X F 0) := by
  cases d with
  | zero =>
    have hh := ht.size
    rw [pow_zero] at hh
    omega
  | succ d =>
    have hh := openNode_spec h ht hn hx hy ha I
    have hc := node_allowance W M d hn
    refine hh.both (j:=openedCost W M d F.jobs.length+1) ?_ (by omega)
      (by unfold zone;omega)
    intro t gt ht'
    have h' := h.next gt (by unfold zone;omega)
    have ht₀ := gt.reg hf
    have he := walk_all B W n b s M d X l r I h' ht ht' (by omega)
    rw [ht₀] at he
    refine he.finish ?_
    rintro u ⟨_,_,_,hu,hp⟩
    omega

end DSA.RAM.UnitHeap
