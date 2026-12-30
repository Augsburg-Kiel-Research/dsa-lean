/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMDrive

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

def Opened (B b s a : ℕ) (X : Instance ℕ) (T : Task) (t : Mem) :=
  Pending B b s X T ((T.node X b s).marks.length+1) t ∧ Result B a (T.first X b s) t

def AfterEntry (B b s a : ℕ) (X : Instance ℕ) (T : Task) (k : ℕ) (v : Output ℕ)
    (zs : List ℕ) (p : ℕ) (t : Mem) :=
  (∃ m, Pending B b s X T k m ∧ Result B a v m ∧ Frozen B m t ∧ m 137 = p) ∧
  Opened B b s (a+v.1.ordinary.length) X (T.child X b s zs) t

theorem enter_spec (h : Params B W n b s X l r m)
    (hp : Pending B b s X T' k m) (hv : Result B a v m)
    (ht : Scope W n b s M (d+1) (a+v.1.ordinary.length) X (T'.child X b s zs))
    (hk : k ≤ B) (hf : m 137 ≤ B) (hz : Vector m 146 zs) (hn : 0 < zs.length) (I : Words) :
    Produces B I enter m (5300*scaleCost W M zs.length) (zone 137 172)
      (AfterEntry B b s a X T' k v zs (m 137)) := by
  have hh := scale_len W M zs.length
  refine (push_spec hp hv hk hf I).step (by unfold zone dest;omega) (by omega) ?_
  intro m₁ g₁ y₁
  have p₁ := h.next g₁ (by unfold dest;omega)
  refine (copyPtr_spec (d:=140) (g₁.vector hz (by decide)) B I).step
    (by unfold zone dest;omega) (by omega) ?_
  intro m₂ g₂ y₂
  have p₂ := p₁.next g₂ (by unfold dest;omega)
  have hy := g₂.pair (g₁.pair hp.inherited)
  have ho := openNode_spec p₂ ht hn y₂ hy (g₂.reg (g₁.reg hv.index)) I
  change Produces _ _ _ _ (5100*scaleCost W M zs.length) _ _ at ho
  refine ho.weaken (by omega) (by unfold zone;omega) ?_
  exact fun _ hh he => ⟨⟨m,hp,hv,(y₁.next g₂).next hh,rfl⟩,he⟩

theorem drive_enter (h : Params B W n b s X l r m)
    (ht : Scope W n b s M j a X T') (hp : Pending B b s X T' (k+1) m)
    (hv : Result B a v m) (hk : k ≤ B) (hf : m 137 ≤ B)
    (hz : T'.gap X b s k = zs) (hn : 0 < zs.length)
    (hc : Scope W n b s M (d+1) (a+v.1.ordinary.length) X (T'.child X b s zs))
    (I : Words) :
    Drive B I m (20*(T'.jobs.length+1) + 5300*scaleCost W M zs.length)
      (AfterEntry B b s a X T' k v zs (m 137)) := by
  let L := 5300*scaleCost W M zs.length
  refine Drive.step (n:=1+(10*(T'.jobs.length+1)+(1+L))) (S:=zone 137 172)
    ?_ (by rw [hp.gaps];omega) (by unfold L;omega) (fun _ h => h)
  refine Produces.branch ((lit 0).lt (register hp.gaps)) (fun _ => ?_) (by omega)
  refine (gapQuery_spec h ht hp hk I).both (j:=1+L) ?_ le_rfl (by unfold zone dest;omega)
  intro t gt yt
  obtain ⟨hp',hx⟩ := yt
  rw [hz] at hx
  have he := gt.reg (rfl : m 137 = m 137)
  have hh := enter_spec (h.next gt (by unfold dest;omega)) hp' (gt.result hv) hc hk
    (he.le.trans hf) hx hn I
  rw [he] at hh
  exact Produces.branch ((lit 0).lt hx.length) (fun _ => hh) (fun hn' => (hn' hn).elim)

theorem drive_skip (h : Params B W n b s X l r m)
    (ht : Scope W n b s M j a X T') (hp : Pending B b s X T' (k+1) m)
    (hv : Result B a v m) (hk : k ≤ B) (hz : T'.gap X b s k = []) (I : Words) :
    Drive B I m (20*(T'.jobs.length+1))
      (fun t => Pending B b s X T' k t ∧ Result B a v t ∧ t 137 = m 137) := by
  refine Drive.step (n:=1+(10*(T'.jobs.length+1)+(1+1))) (S:=zone 137 172)
    ?_ (by rw [hp.gaps];omega) (by omega) (fun _ h => h)
  refine Produces.branch ((lit 0).lt (register hp.gaps)) (fun _ => ?_) (by omega)
  refine (gapQuery_spec h ht hp hk I).both (j:=1+1) ?_ le_rfl (by unfold zone dest;omega)
  intro t gt yt
  obtain ⟨hp',hx⟩ := yt
  rw [hz] at hx
  refine Produces.branch ((lit 0).lt hx.length) (by simp) (fun _ => ?_)
  refine (scalar (d:=145) (register hp'.gaps) hk).weaken le_rfl (by unfold zone dest;omega) ?_
  exact fun _ hh he =>
    ⟨⟨hh.vector hp'.jobs (by decide),hh.vector hp'.routes (by decide),
      hh.pair hp'.inherited,he⟩,hh.result (gt.result hv),hh.reg (gt.reg (rfl : m 137 = m 137))⟩

end DSA.RAM.UnitHeap
