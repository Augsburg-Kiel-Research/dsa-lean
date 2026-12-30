/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMCode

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


variable {ps qs : Located ℕ}

def renumber :=
  tab 173 (length 164) (branch .equal (reg 1 % E.lit 3) (.lit 1)
    (put (entry 164 (reg 1) + reg 170)) (put (entry 164 (reg 1))))

theorem renumber_spec (hx : Vector m 164 xs) (hk : m 170 = k)
    (he : Renumbered k xs ys) (hw : ∀ i ∈ ys, i ≤ B) (I : Words) :
    Produces B I renumber m (tabCost ys.length 2) (dest 173) (fun u => Buffer B u 173 ys) := by
  have hh : Produces B I renumber m (tabCost ys.length 2) (dest 173)
      (fun u => Vector u 173 ys) := by
    refine tab_spec (hx.length.eq he.1) ?_
    intro i hi t ht hj _
    have hi' := hi.trans_eq he.1.symm
    have hu := (ht.vector hx).entry (register (B:=B) (I:=I) hj) hi'
    have hc := (register (B:=B) (I:=I) hj).mod (lit 3) (by decide)
    refine Fills.branch (n:=1) (hc.equal (lit 1)) ?_ ?_
    · intro he'
      exact fill ((hu.add (register (ht.reg hk))).eq
        (by rw [he.2 i hi' hi,ite_eq_left he'])) (hw _ (List.getElem_mem _))
    · intro he'
      exact fill (hu.eq (by rw [he.2 i hi' hi,ite_eq_right he'])) (hw _ (List.getElem_mem _))
  exact hh.done (fun _ _ h => ⟨h,hw⟩)

def finalizeUnit :=
  renumber ▷ paste 169 173 135 ▷ set (.lit 136) (reg 170 + (reg 160 - E.lit 1))

theorem finalizeUnit_spec (h : Params B W n b s X l r m)
    (ha : Buffer B m 169 (unitCode 1 ps)) (hp : m 170 = ps.length)
    (ho : Vector m 164 (unitCode 1 qs)) (hq : m 160 = 1+qs.length)
    (hl : Labels n xs) (hn : xs.length ≤ B)
    (hc : Box.UnitBoxes X b s xs (groups (ps++qs))) (hd : LocatedCorrect X b (ps++qs))
    (I : Words) :
    Produces B I finalizeUnit m (50*(xs.length+1)) (zone 135 173) (UnitAnswer b s X xs) := by
  have hh := code_small hc hd hl (h.labels.trans h.space) h.box hn
  have he := code_length hc
  have hv := (groups_lengths hc).trans hn
  rw [List.length_append] at hv
  rw [unitCode_append] at hh he
  rw [List.length_append] at he
  have hw : ∀ i ∈ unitCode (1+ps.length) qs, i ≤ B :=
    fun i hi => hh _ (List.mem_append_right _ hi)
  refine (renumber_spec ho hp (renumber_code _ _ _) hw I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₁ g₁ y₁
  refine ((g₁.buffer ha).paste (d:=135) y₁ I).step
    (by unfold zone dest;omega) (by unfold tabCost;omega) ?_
  intro m₂ g₂ y₂
  have hi := ((register (B:=B) (I:=I) (g₂.reg (g₁.reg hq))).sub (lit 1)
    (by omega)).eq (show 1+qs.length-1=qs.length by omega)
  refine (scalar (d:=136) ((register (g₂.reg (g₁.reg hp))).add hi) hv).weaken
    (by unfold tabCost;omega) (by unfold zone dest;omega) ?_
  intro t ht ht'
  refine ⟨ps++qs,hd,hc,?_,?_⟩
  · rw [unitCode_append]
    exact ht.vector y₂.toVector (by decide)
  · rw [List.length_append]
    exact ht'

end DSA.RAM.UnitHeap
