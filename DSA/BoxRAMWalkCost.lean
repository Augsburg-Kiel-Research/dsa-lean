/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMSibling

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

def walkRate (W M : ℕ) := 20000 * unitCost W * ((M+1)*(M+1))
def subtree (W M d n : ℕ) := d*walkRate W M*n
def openedCost (W M d n : ℕ) := 1000*scaleCost W M n + subtree W M d n
def cursorCost (W M d n k y : ℕ) := 80*(n+1)*k + subtree W M d y

theorem node_allowance (W M d : ℕ) (hn : 0 < n) :
    5300*scaleCost W M n + openedCost W M d n ≤ subtree W M (d+1) n := by
  have hh := Nat.mul_le_mul_right (unitCost W * ((M+1)*(M+1)))
    (show n+1 ≤ 2*n by omega)
  unfold openedCost subtree walkRate scaleCost traffic
  linarith [Nat.zero_le (unitCost W*((M+1)*(M+1))*n)]

theorem cursor_step (W M d n k y z : ℕ) :
    (80*(n+1)+subtree W M d z) + cursorCost W M d n k y =
      cursorCost W M d n (k+1) (z+y) := by
  unfold cursorCost subtree
  ring

theorem cursor_allowance (h : Scope W n b s M (d+1) a X F) (hr : Recover.Ranked X l r) :
    let k := (F.node X b s).marks.length+1
    cursorCost W M d F.jobs.length k (F.waiting X b s k).length ≤
      openedCost W M d F.jobs.length := by
  let k := (F.node X b s).marks.length+1
  have hx : (F.waiting X b s k).length ≤ F.jobs.length :=
    (List.length_filter_le _ _).trans ((Nat.le_add_left _ _).trans_eq h.part_count)
  have he : k ≤ 2*(M+1) := by
    have hh : (F.node X b s).marks.length ≤ 1+2*F.old.length :=
      marks_length hr _ _
    have := h.limit
    unfold k
    omega
  have hm := Nat.mul_le_mul ((traffic_len W F.jobs.length).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))) he
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hx)
  change 80 * (F.jobs.length+1)*k ≤ 1000*scaleCost W M F.jobs.length
  unfold scaleCost
  linarith [Nat.zero_le (traffic W F.jobs.length * ((M+1)*(M+1)))]

def Finished (B b s M a : ℕ) (X : Instance ℕ) (F : Task) (p : ℕ) (t : Mem) :=
  ∃ v, Complete X b s M F v ∧ Result B a v t ∧ t 145 = 0 ∧ t 137 = p

def Resume (B b s M a : ℕ) (X : Instance ℕ) (F : Task) (k p : ℕ) (t : Mem) :=
  Pending B b s X F k t ∧ t 137 = p ∧
    ∃ v, PartialSolution X b s M F k v ∧ Result B a (combined F X b s v) t

def Walks (B W n b s M d : ℕ) (X : Instance ℕ) (l r : ℕ → ℕ) (I : Words) :=
  ∀ {F : Task} {m a}, Params B W n b s X l r m →
    Scope W n b s M (d+1) a X F → Opened B b s a X F m → m 137 ≤ B →
    Drive B I m (openedCost W M d F.jobs.length) (Finished B b s M a X F (m 137))

theorem child_ptr (hf : Frozen B m t) (hs : Space B t k) : t 137 ≤ B :=
  hf.header.ptr hs

theorem walks_ptr (h : Walks B W n b s M d X l r I)
    (hp : Params B W n b s X l r t)
    (ht : Scope W n b s M (d+1) a X F) (ho : Opened B b s a X F t)
    (hf : Frozen B m t) :
    Drive B I t (openedCost W M d F.jobs.length) (Finished B b s M a X F (t 137)) :=
  fun hs => h hp ht ho (child_ptr hf hs) hs

end DSA.RAM.UnitHeap
