/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMStartNode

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

def openNode :=
  initialNode ▷ inheritRows ▷ set (.lit 145) (length 143 + E.lit 1)

theorem openNode_spec (h : Params B W n b s X l r m)
    (ht : Scope W n b s M (d+1) a X T') (hn : 0 < T'.jobs.length)
    (hx : Vector m 140 T'.jobs) (hy : Pair B 141 139 T'.old T'.color m)
    (ha : m 160 = a) (I : Words) :
    Produces B I openNode m (5100*scaleCost W M T'.jobs.length) (zone 139 167)
      (fun t => Pending B b s X T' ((T'.node X b s).marks.length+1) t ∧
        Result B a (T'.first X b s) t) := by
  let p := T'.node X b s
  have ht' := scale_old W M T'.jobs.length
  have hc := ht.next_limit
  rw [Scope.next_size] at hc
  have hl := (arrivals_perm X p.group.residual).length_eq
  have he : T'.old.length + (arrivals X p.group.residual).length ≤ M := by
    rw [hl]
    exact (Nat.le_add_right _ _).trans hc
  have hp := marks_length h.ranked T'.jobs T'.old
  have hr := ht.room
  have hh : p.marks.length+1 ≤ B := by
    change (marks X T'.jobs T'.old).length+1 ≤ B
    have := h.space
    omega
  refine (initialNode_spec h ht hn hx hy ha I).step
    (by unfold zone;omega) (by omega) ?_
  intro m₁ g₁ y₁
  have hi : Pair B 141 139 T'.old p.color m₁ :=
    y₁.old.congr (fun i hi => ht.spec.agrees i (List.mem_toFinset.mpr hi))
  have hcur : Pair B 166 167 (arrivals X p.group.residual) p.color m₁ := y₁.current
  refine (inheritRows_spec hi hcur I).step (by unfold zone dest;omega) (by omega) ?_
  intro m₂ g₂ y₂
  have hm := g₂.vector y₁.marks (by decide)
  have he' : ((T'.prior X b s).map Dispatch.mark).length = p.marks.length :=
    (List.length_map _).trans ht.prior_length
  refine (scalar (d:=145) ((hm.length.eq he').add (lit 1)) hh).weaken
    (by omega) (by unfold zone dest;omega) ?_
  exact fun _ hh h' => ⟨⟨hh.vector (g₂.vector y₁.jobs (by decide)) (by decide),
    hh.vector (g₂.vector y₁.routes (by decide)) (by decide),hh.pair y₂,h'⟩,
    hh.result (g₂.result y₁.result)⟩

end DSA.RAM.UnitHeap
