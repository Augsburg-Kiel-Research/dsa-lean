/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMNodeCost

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

structure Pending (B b s : ℕ) (X : Instance ℕ) (T : Task) (k : ℕ) (m : Mem) : Prop where
  jobs : Vector m 140 T.jobs
  routes : Vector m 144 (UnitHeap.routes X (T.prior X b s) T.jobs)
  inherited : Pair B 141 139 (T.inheritList X b s) (T.node X b s).color m
  gaps : m 145 = k

def Task.first (T : Task) (X : Instance ℕ) (b s : ℕ) : Output ℕ :=
  ((T.node X b s).group,(T.node X b s).color)

def initialNode := prepare ▷ distribute ▷ paint

structure InitialNode (B b s a : ℕ) (X : Instance ℕ) (T : Task) (m : Mem) : Prop where
  jobs : Vector m 140 T.jobs
  routes : Vector m 144 (UnitHeap.routes X (T.prior X b s) T.jobs)
  marks : Vector m 143 ((T.prior X b s).map Dispatch.mark)
  old : Pair B 141 139 T.old T.color m
  current : Pair B 166 167 (arrivals X (T.node X b s).group.residual) (T.node X b s).color m
  result : Result B a (T.first X b s) m

theorem initialNode_spec (h : Params B W n b s X l r m)
    (ht : Scope W n b s M (d+1) a X T') (hn : 0 < T'.jobs.length)
    (hx : Vector m 140 T'.jobs) (hy : Pair B 141 139 T'.old T'.color m)
    (ha : m 160 = a) (I : Words) :
    Produces B I initialNode m (5000*scaleCost W M T'.jobs.length) (zone 142 167)
      (InitialNode B b s a X T') := by
  let p := T'.node X b s
  have hm := marks_length h.ranked T'.jobs T'.old
  have hh := ht.room
  have hB := h.space
  have h₀ : T'.old.length ≤ M := by have := ht.limit; omega
  have h₁ := scale_prepare (W:=W) (xs:=T'.jobs) h.ranked h₀
  have h₂ := scale_regions W T'.jobs.length (show (T'.prior X b s).length ≤ 1+2*M by
    rw [ht.prior_length];omega)
  have h₃ := scale_paint W ht
  have hh' : amount p.group ≤ T'.jobs.length := (Nat.le_add_right _ _).trans_eq ht.part_count
  have hg := ht.number
  have hf := prepare_spec h.toInput hx hy.labels.toVector ht.labels ht.past ht.marks_fit hn
    (by omega) I
  refine (hf.relax le_rfl touched_zone).step (by unfold zone;omega) (by omega) ?_
  intro m₁ g₁ y₁
  have p₁ := h.next g₁ (by unfold zone;omega)
  have x₁ := g₁.vector hx (by decide)
  have hp := g₁.pair hy
  have hv := distribute_spec p₁ x₁ ht.labels ht.nodup y₁.routed y₁.marks (g₁.reg ha)
    (by omega) (by omega)
    (by change amount (tailBatches _ _ _ _ (T'.prior X b s) _ (T'.prior X b s)) ≤ _;rw [ht.distribute_eq];exact hh')
    (by rw [show (codes X (levels (b*s*s)) T'.jobs T'.old).length =
      (marks X T'.jobs T'.old).length from ht.prior_length];omega) I
  change Produces _ _ _ _ (13+regionsCost W T'.jobs.length (T'.prior X b s).length) _
    (Acc B a (tailBatches X b s T'.jobs (T'.prior X b s) 1 (T'.prior X b s))) at hv
  rw [ht.distribute_eq] at hv
  refine hv.step (by unfold zone;omega) (by omega) ?_
  intro m₂ g₂ y₂
  have p₂ := p₁.next g₂ (by unfold zone;omega)
  have hp' := g₂.pair hp
  have hxl : Labels n p.group.residual := fun i hi => ht.labels _ (ht.residual_mem i hi)
  have hh'' := ht.residual_count
  have hpaint := paint_spec p₂.toInput hp'.labels.toVector (g₂.vector y₁.flags (by decide))
    hp'.colors.toVector y₂.reserve.toVector hxl ht.residual_nodup ht.past_bound (by omega) I
  refine hpaint.weaken (by omega) (by unfold zone;omega) ?_
  intro t gt yt
  have hpz := arrivals_perm X p.group.residual
  have hu : Pair B 166 167 (arrivals X p.group.residual) p.color t := by
    refine ⟨⟨yt.1,h.small (hxl.perm hpz)⟩,yt.2,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (ht.next_bound j (Finset.mem_union_right _ (List.mem_toFinset.mpr
      (hpz.mem_iff.mp hj)))).le.trans (ht.rows.trans h.space)
  exact ⟨gt.vector (g₂.vector x₁ (by decide)) (by decide),
    gt.vector (g₂.vector y₁.routed (by decide)) (by decide),
    gt.vector (g₂.vector y₁.marks (by decide)) (by decide),
    gt.pair hp',hu,⟨⟨_,hpz,hu,gt.buffer y₂.packed⟩,gt.reg y₂.index⟩⟩

end DSA.RAM.UnitHeap
