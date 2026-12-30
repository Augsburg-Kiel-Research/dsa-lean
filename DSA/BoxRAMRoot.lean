/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMWalk
public import DSA.BoxRAMReturn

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

open Box.Fast (width rowCount Located groups LocatedCorrect)


def root (X : Instance ℕ) (xs : List ℕ) : Task :=
  ⟨(Box.byStart X).sort xs,[],fun _ => 0⟩

theorem UnitArgs.params (h : UnitArgs B W n b s X l r xs m) : Params B W n b s X l r m := by
  have hh := h.enough
  exact ⟨h.toInput,h.rows,h.strips,h.rowsPos,h.stripsPos,
    (Nat.le_mul_of_pos_right _ h.stripsPos).trans (by omega),by omega,h.wide⟩

theorem UnitArgs.scope (h : UnitArgs B W n b s X l r xs m) :
    Scope W n b s (width b s xs.length) xs.length.size 1 X (root X xs) := by
  have hp := (Box.byStart X).perm xs
  have hh := h.enough
  unfold rowCount at hh
  refine ⟨h.rowsPos,h.stripsPos,?_,h.labelsOK.perm hp,by simp [root,Labels],
    hp.nodup_iff.mpr h.nodup,by simp [root],?_,?_,?_,by omega,?_⟩
  · exact ⟨Box.Fast.arrivals X xs,⟨by simp [root],by simp [root]⟩,by simp [root],
      by
        change (Box.changing X ∅ (Box.Algorithm.support X ((Box.byStart X).sort xs))).card ≤ _
        simp [Box.changing,Box.touching,Finset.filter_empty]⟩
  · exact hp.length_eq.trans_lt (Nat.lt_size_self _)
  · simp [root,Box.Fast.width]
  · simp only [root,hp.length_eq,List.length_nil];omega
  · simp only [root,hp.length_eq];omega

def setup := startSort 134 140 ▷ blank 141 ▷ blank 139 ▷
  set (.lit 137) (.lit 0) ▷ set (.lit 160) (.lit 1)

theorem setup_spec (h : UnitArgs B W n b s X l r xs m) (I : Words) :
    Produces B I setup m (70*traffic W xs.length) (zone 137 160)
      (fun t => Vector t 140 (root X xs).jobs ∧
        Pair B 141 139 (root X xs).old (root X xs).color t ∧ t 137 = 0 ∧ t 160 = 1) := by
  have hc := sort_traffic W (le_refl xs.length)
  have := traffic_len W xs.length
  have hb : 1 ≤ B := by have := h.params.size;have := h.space;omega
  refine (startSort_spec (d:=140) h.toInput h.items h.labelsOK I).step
    (by unfold zone changes dest;omega) (by omega) ?_
  intro m₁ g₁ y₁
  refine (empty_buffer B I m₁ (d:=141)).step (by unfold zone dest;omega) (by omega) ?_
  intro m₂ g₂ y₂
  refine (empty_buffer B I m₂ (d:=139)).step (by unfold zone dest;omega) (by omega) ?_
  intro m₃ g₃ y₃
  refine (scalar (d:=137) (lit 0) (Nat.zero_le B)).step (by unfold zone dest;omega) (by omega) ?_
  intro m₄ g₄ y₄
  refine (scalar (d:=160) (lit 1) hb).weaken (by omega) (by unfold zone dest;omega) ?_
  intro t gt ht
  exact ⟨gt.vector (g₄.vector (g₃.vector (g₂.vector y₁ (by decide)) (by decide))
      (by decide)) (by decide),
    ⟨gt.buffer (g₄.buffer (g₃.buffer y₂)),gt.buffer (g₄.buffer y₃)⟩,gt.reg y₄,ht⟩

def computeRows := setup ▷ solve
def solveCost (W b s x : ℕ) := 70*traffic W x + (subtree W (width b s x) x.size x+1)
def Solution (b s : ℕ) (X : Instance ℕ) (xs : List ℕ) (v : Output ℕ) :=
  Complete X b s (width b s xs.length) (root X xs) v

theorem computeRows_spec (h : UnitArgs B W n b s X l r xs m) (hn : 0 < xs.length) (I : Words) :
    Produces B I computeRows m (solveCost W b s xs.length) (zone 137 172)
      (fun t => ∃ v, Solution b s X xs v ∧ Result B 1 v t) := by
  unfold solveCost
  refine (setup_spec h I).both ?_ le_rfl (by unfold zone;omega)
  intro t gt ht
  have hp := h.params.next gt (by unfold zone;omega)
  have hl : (root X xs).jobs.length = xs.length := ((Box.byStart X).perm _).length_eq
  have he := solve_spec hp h.scope (by rw [hl];exact hn) ht.1 ht.2.1 ht.2.2.2 ht.2.2.1 I
  rw [hl] at he
  refine he.done ?_
  rintro _ _ ⟨v,hv,hr,_⟩
  exact ⟨v,hv,hr⟩

end DSA.RAM.UnitHeap
