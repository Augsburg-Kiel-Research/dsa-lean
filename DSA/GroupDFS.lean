/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupTraverse

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block


namespace Frames

variable {m n v : Mem} {I : Words} {B i j k l a d r x y h R N : ℕ}
    {u t : Fin 8} {o : Fin 3} {b : Bool}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Config ι B} {c : Call ι} {A : Finset ι}
open DSA.Machine.Boxing.Outer (Answer combine)
variable {Y Z : Answer}

variable {P Q : ℕ → Prop}

variable {u : Call ι} {S : Finset ι}

variable {xs : List ι}

/-- Both the depth budget and the time scale are fixed before
entering the grouping phase. No initialization of an empty frame
or of unused record slots is needed. -/
structure RootInput (C : Config ι B) (xs : List ι) (N : ℕ) (m : Mem) : Prop where
  grid : C.w = 2^depthBound N
  depth : C.maxDepth = depthBound N
  room : afterTmp C.N C.R + (C.maxDepth+1)*basePtr C.N C.R ≤ B
  order : xs.Pairwise (fun i j => C.tag i < C.tag j)
  covers : ∀ i, i ∈ xs
  range : ∀ i, 0 ≤ C.X.start i ∧ C.X.stop i ≤ N
  env : Env C ([],[]) (afterTmp C.N C.R) m
  loaded : Loaded C (root xs N) m

omit [DecidableEq ι] in
theorem RootInput.nodup (h : RootInput C xs N m) : xs.Nodup :=
  h.order.imp (fun e => fun h => by subst_vars;exact lt_irrefl _ e)

theorem RootInput.legal (h : RootInput C xs N m) :
    Legal C (depthBound N) ∅ (root xs N) := by
  refine ⟨ready_root C.small h.nodup h.range,h.depth.symm.le,?_,?_⟩
  · rw [h.grid]
    exact ⟨0,by simp [Code,root]⟩
  · rw [h.grid]
    simpa [root] using Grid.integer (N+1) (depthBound N)

theorem execute (h : Env C ([],[]) (afterTmp C.N C.R) m)
    (hv : Exact.Valid B I) (hg : Legal C r A c) (hl : Loaded C c m)
    (hc : c.past.moving = [])
    (hb : afterTmp C.N C.R + (r+1)*basePtr C.N C.R ≤ B) :
    ∃ n, Runs B I group m n (total C) ∧ Fixed C.N C.R (afterTmp C.N C.R) m n ∧
      Env C (out C r c) (afterTmp C.N C.R) n := by
  have hf : Fits ([],[]) c.todo.length C.N :=
    ⟨by simpa [Catalogue.amount] using C.length hg.ready.records,
      by simpa using C.length hg.ready.records⟩
  have he : afterTmp C.N C.R + basePtr C.N C.R ≤ B := by rw [Nat.succ_mul] at hb;omega
  obtain ⟨v,hv',ha,h₁,h₂⟩ := h.save hv hf le_rfl he hg (of_loaded hl) hl.rows
  obtain ⟨n,hn,hd,h₃,_⟩ := traverse C hv r h₁ hf le_rfl hb hg h₂
  have ht := hv'.seq (hn _ _ (h₃.finish I))
  have hs : combine ([],[]) (out C r c) = out C r c := by simp [combine]
  rw [hs] at h₃
  exact ⟨n,ht.weaken (total_le hg hc),(ha.fixed le_rfl).trans hd,h₃⟩

/-- An executable depth-first traversal. The only stack space charged
per call is a constant-size header, the active lists and the bounded
table of row masses. The journal includes both the row assignment for
each residual job and the ordered ordinary groups. -/
theorem dfs_spec (h : RootInput C xs N m) (hv : Exact.Valid B I) :
    let z := compute C.X C.tag C.τ xs N
    ∃ n, Runs B I group m n (total C) ∧ Fixed C.N C.R (afterTmp C.N C.R) m n ∧
      Env C z.out (afterTmp C.N C.R) n ∧ Fits z.out 0 C.N := by
  have hb := h.room
  rw [h.depth] at hb
  obtain ⟨n,hn,ha,he⟩ := execute h.env hv h.legal h.loaded rfl hb
  refine ⟨n,hn,ha,he,?_,?_⟩
  · rw [add_zero]
    exact (Catalogue.count_le (c := root xs N) C.small h.nodup C.tags).trans (C.length h.nodup)
  · rw [add_zero]
    exact (group_count h.legal).trans (C.length h.nodup)

end Frames
end DSA.RAM.Grouping
