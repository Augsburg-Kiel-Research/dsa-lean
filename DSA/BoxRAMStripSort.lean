/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMProject

@[expose] public section

namespace DSA.RAM.UnitHeap
open Exact Exact.Term
open scoped DSA.RAM.Block
variable {B a b n k j d i y x s : ℕ} {I : Words} {m t u : Mem}
   {xs ys zs : List ℕ} {e f : E} {P Q : Mem → Prop} {S T : ℕ → Prop} {c g : Cmd}
variable {X : Instance ℕ} {l r : ℕ → ℕ} {W : ℕ}

variable {ps : Strips.Records}

def stripLabel := entry 158 (E.lit 2 * reg 1)
def stripNumber := entry 158 (E.lit 2 * reg 1 + E.lit 1)
def stripBase := stripNumber * reg 131
def writeKey :=
  branch .less (stripNumber % E.lit 2) (.lit 1)
    (put (stripBase + (reg 131 - entry 129 stripLabel)))
    (put (stripBase + entry 128 stripLabel))

def stripSort := order 159 (length 158 / E.lit 2) (reg 131 * reg 131) writeKey ▷ project

theorem stripSort_cost (W i : ℕ) :
    orderCost i (W*W) 2 + tabCost i 1 ≤ 100 * traffic W i := by
  have hh := sortCost_bound i (W*W) 2
  have he : (W*W).size+1 ≤ 2*unitCost W := by
    have := square_size W
    have := unit_size W
    omega
  have ht := Nat.mul_le_mul_left ((2+48)*(i+1)) he
  unfold sortCost at hh
  unfold traffic
  exact hh.trans (ht.trans (by ring_nf;exact le_rfl))

theorem writeKey_spec (h : Input B W n X l r m)
    (hx : Vector m 158 (pairWords ps)) (hi : i < ps.length)
    (hi' : Term B I m (reg 1) i) (hl : ps[i].1 < n) (hw : stripKey W l r ps[i] ≤ B) :
    Fills B I writeKey m (stripKey W l r ps[i]) 2 := by
  have hj := (lit 2).mul hi'
  have hu := (hx.entry hj (by rw [pairWords_length];omega)).eq (pair_left hi)
  have hv := (hx.entry (hj.add (lit 1)) (by rw [pairWords_length];omega)).eq (pair_right hi)
  have hW := register (B:=B) (I:=I) h.width
  have hp := hv.mul hW
  refine Fills.branch (n:=1) ((hv.mod (lit 2) (by decide)).lt (lit 1)) ?_ ?_
  · intro hm
    have ht := hp.add (hW.sub (h.right.field hu hl) (h.cap _ hl).2)
    exact fill (ht.eq (by simp [stripKey,stripDigit,show ps[i].2%2 = 0 by omega])) hw
  · intro hm
    have ht := hp.add (h.left.field hu hl)
    exact fill (ht.eq (by simp [stripKey,stripDigit,show ps[i].2%2 ≠ 0 by omega])) hw

theorem stripSort_spec (h : Params B W n b s X l r m)
    (hx : Vector m 158 (pairWords ps))
    (hl : ∀ z ∈ ps, z.1 < n ∧ z.2 < W) (I : Words) :
    Produces B I stripSort m (100*traffic W ps.length) (fun i => dest 159 i ∨ dest 161 i)
      (fun t => Vector t 161 (((byStrip X).order.sort ps).map Prod.fst)) := by
  let key := fun i => stripKey W l r (record ps i)
  have hu : W*W ≤ B := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by have := h.size;omega : 0 < W) (by decide : 2 ≤ 8)).trans h.big
  have hb (i : ℕ) (hi : i < ps.length) : key i ≤ W*W := by
    unfold key
    rw [record_get hi]
    have hh := hl _ (List.getElem_mem hi)
    exact (strip_key_lt h.ranked (h.cap _ hh.1).1 hh.2).le
  have hr (i : ℕ) (hi : i < ps.length) (j : ℕ) (hj : j < ps.length) :
      decide (key i ≤ key j) = (byStrip X).rel ps[i] ps[j] := by
    unfold key
    rw [record_get hi,record_get hj]
    exact strip_key_le h.ranked (h.cap _ (hl _ (List.getElem_mem hi)).1)
      (h.cap _ (hl _ (List.getElem_mem hj)).1)
  have hs : Term B I m (length 158 / E.lit 2) ps.length :=
    (hx.length.div (lit 2) (by decide)).eq (by rw [pairWords_length];omega)
  have ht := indexed_spec (d:=159) (j:=2) (key:=key) (c:=writeKey) hs
    (fun i hi t h' hj => by
      have hh := (hb i hi).trans hu
      unfold key at *
      rw [record_get hi] at hh ⊢
      exact writeKey_spec (h.read h') (h'.vector hx) hi hj (hl _ (List.getElem_mem hi)).1 hh)
    (fun t h' => (register (h'.reg h.width)).mul (register (h'.reg h.width))) hu hb
  have hc := stripSort_cost W ps.length
  refine ht.step (by unfold dest;omega) (by omega) ?_
  intro t hg hv
  have hw (z : ℕ × ℕ) (hz : z ∈ ps) : z.1 ≤ B := (hl z hz).1.le.trans (h.labels.trans h.space)
  exact (project_spec (hg.vector hx (by decide)) hv hw hb hr I).relax
    (by omega) (by unfold dest;omega)

theorem sorted_transcript (X : Instance ℕ) (hb : 0 < b) (hs : 0 < s) (hd : xs.Nodup) :
    ((byStrip X).order.sort (transcript X b s xs)).map Prod.fst =
      (Box.cohort X b s xs).ordinary.flatten := by
  have hv := paired X b s hd
  have hz : (transcript X b s xs).Nodup := by
    have hh : (Strips.rest X b s xs).Nodup := by
      have hy : (Strips.rest X b s xs).filter Box.Fast.liveAll = Strips.rest X b s xs :=
        List.filter_eq_self.mpr fun _ _ => rfl
      have hp := hv.nodup
      rw [← hv.left,hy] at hp
      exact ((Box.Fast.startOrder X).order.perm _).nodup_iff.mp hp
    exact ((transcript_perm X hb hs hd).nodup_iff.mpr hh).of_map _
  have he := strip_order X b s (Strips.rest X b s xs).length 0 Box.Fast.liveAll
    ((Box.byStart X).sort (Strips.rest X b s xs)) (Strips.rest X b s xs) hz
  exact he.trans (congrArg List.flatten (Box.Fast.alternating_spec X b s hd).1)

end DSA.RAM.UnitHeap
