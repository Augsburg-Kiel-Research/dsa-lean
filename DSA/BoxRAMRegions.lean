/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMAccumulate

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

open Box (Cohort cohort)
variable {v : Cohort ℕ} {ms ns : List ℚ}

def portion (X : Instance ℕ) (xs : List ℕ) (ms : List ℚ) (k : ℕ) :=
  xs.filter fun i => decide (Dispatch.pick X i 1 ms = k)

def tailBatches (X : Instance ℕ) (b s : ℕ) (xs : List ℕ) (ms : List ℚ) (k : ℕ)
    (ns : List ℚ) :=
  Dispatch.assigned X b s xs (fun i => Dispatch.pick X i 1 ms) k ns

def oneRegion :=
  keep 140 146 (regionTest 145) ▷ issue ▷ set (.lit 145) (reg 145 + E.lit 1)
def regions := loop (reg 145) (E.lit 1 + length 143) oneRegion

theorem oneRegion_spec (h : Params B W n b s X l r m)
    (hx : Vector m 140 xs) (hl : Labels n xs) (hd : xs.Nodup)
    (hr : Vector m 144 (routes X ms xs)) (ha : Acc B a v m) (hj : m 145 = k)
    (hc : 2+2*xs.length ≤ W) (hg : a+xs.length ≤ B)
    (hk : amount v + (portion X xs ms k).length ≤ xs.length)
    (he : k+1 ≤ B) (I : Words) :
    Produces B I oneRegion m (1200*traffic W xs.length) (zone 145 164)
      (fun t => Acc B a (v.join (cohort X b s (portion X xs ms k))) t ∧ t 145 = k+1) := by
  have ht := traffic_len W xs.length
  refine (region_spec hx (h.small hl) hr hj I).step
    (by unfold zone dest;omega) (by unfold keepCost tabCost;omega) ?_
  intro m₁ g₁ y₁
  have p₁ := h.next g₁ (by unfold dest;omega)
  refine (issue_spec p₁ y₁ (hl.filter _) (hd.filter _) hc (ha.next g₁) hg hk I).step
    (by unfold zone;omega) (by unfold keepCost tabCost;omega) ?_
  intro m₂ g₂ y₂
  refine (scalar (d:=145) ((register (g₂.reg (g₁.reg hj))).add (lit 1)) he).weaken
    (by unfold keepCost tabCost;omega) (by unfold zone dest;omega) ?_
  exact fun _ hh hp => ⟨y₂.next hh,hp⟩

def regionsCost (W x z : ℕ) := z*(1200*traffic W x+1)+1

theorem regions_spec (h : Params B W n b s X l r m)
    (hx : Vector m 140 xs) (hl : Labels n xs) (hd : xs.Nodup)
    (hr : Vector m 144 (routes X ms xs)) (hm : Vector m 143 (ms.map Dispatch.mark))
    (ha : Acc B a v m) (hj : m 145 = k) (hc : 2+2*xs.length ≤ W) (hg : a+xs.length ≤ B)
    (hk : amount v + amount (tailBatches X b s xs ms k ns) ≤ xs.length)
    (he : k+ns.length = 1+ms.length) (hw : 1+ms.length ≤ B) (I : Words) :
    Produces B I regions m (regionsCost W xs.length ns.length) (zone 145 164)
      (Acc B a (v.join (tailBatches X b s xs ms k ns))) := by
  induction ns generalizing m v k with
  | nil =>
    have hv : v.join (tailBatches X b s xs ms k []) = v := by
      simp [tailBatches,Dispatch.assigned,Cohort.join,Dispatch.zero]
    rw [hv]
    exact Produces.stop (register hj) ((lit 1).add hm.length)
      (by rw [List.length_map];simp at he;omega) (by simp [regionsCost]) ha
  | cons j ns ih =>
    let w := cohort X b s (portion X xs ms k)
    let w' := tailBatches X b s xs ms (k+1) ns
    change amount v + amount (w.join w') ≤ xs.length at hk
    rw [amount_join] at hk
    have hh : amount w = (portion X xs ms k).length := amount_cohort X h.bp h.sp _
    rw [List.length_cons] at he
    have hy := oneRegion_spec h hx hl hd hr ha hj hc hg (by omega) (by omega) I
    refine hy.cont (j:=regionsCost W xs.length ns.length) (register hj)
      ((lit 1).add hm.length) (by rw [List.length_map];omega)
      (fun _ h => h) (by rw [regionsCost,regionsCost,List.length_cons,Nat.succ_mul ns.length];omega) ?_
    intro t gt ht
    have p := h.next gt (by unfold zone;omega)
    have hnext := ih p (gt.vector hx (by decide)) (gt.vector hr (by decide))
      (gt.vector hm (by decide)) ht.1 ht.2 (by
        rw [amount_join]
        change amount v + amount w + amount w' ≤ xs.length
        omega) (by omega)
    rw [Dispatch.join_assoc] at hnext
    exact hnext

def distribute := beginAcc ▷ regions

theorem distribute_spec (h : Params B W n b s X l r m)
    (hx : Vector m 140 xs) (hl : Labels n xs) (hd : xs.Nodup)
    (hr : Vector m 144 (routes X ms xs)) (hm : Vector m 143 (ms.map Dispatch.mark))
    (ha : m 160 = a) (hc : 2+2*xs.length ≤ W) (hg : a+xs.length ≤ B)
    (hk : amount (tailBatches X b s xs ms 1 ms) ≤ xs.length)
    (hw : 1+ms.length ≤ B) (I : Words) :
    Produces B I distribute m (13+regionsCost W xs.length ms.length)
      (zone 145 164) (Acc B a (tailBatches X b s xs ms 1 ms)) := by
  refine (beginAcc_spec ha (by omega : 1 ≤ B) I).both (j:=regionsCost W xs.length ms.length)
    ?_ le_rfl (fun _ h => h)
  intro t gt ht
  have p := h.next gt (by unfold zone;omega)
  have hy := regions_spec (ns:=ms) p (gt.vector hx (by decide)) hl hd
    (gt.vector hr (by decide)) (gt.vector hm (by decide)) ht.1 ht.2 hc hg
    (by simpa [amount,Dispatch.zero] using hk) rfl hw I
  exact hy

end DSA.RAM.UnitHeap
