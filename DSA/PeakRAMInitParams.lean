/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitInput
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

variable {n d B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t : Mem}

def generate := Order.beginParams ▷ Order.addCounts ▷ Order.endParams ▷ Order.multiply 18 19 1 18
def genCost (d : ℕ) := Order.startCost + (Order.countsCost (Restore.degree d) +
  ((1+Order.multCost 40)+Order.multCost 18))

structure Params (d : ℕ) (m : Mem) : Prop where
  degree : m 12 = Restore.degree d
  tiny : m 13 = (header (Restore.degree d)).tiny
  levels : m 14 = Parameters.classes (Restore.degree d)
  den : m 18 = q d ^ 18
  recip : m 19 = q d

omit [Nonempty (Fin n)] in
theorem Params.keep (p : Params d m) (h : ∀ i, 12 ≤ i → i ≤ 19 → t i = m i) :
    Params d t :=
  ⟨(h _ (by decide) (by decide)).trans p.degree,(h _ (by decide) (by decide)).trans p.tiny,
    (h _ (by decide) (by decide)).trans p.levels,(h _ (by decide) (by decide)).trans p.den,
    (h _ (by decide) (by decide)).trans p.recip⟩

omit [Nonempty (Fin n)] in
theorem Params.update (p : Params d m) (i x : ℕ) (h : i < 12 ∨ 19 < i := by decide) :
    Params d (write m i x) := p.keep fun j hj hj' => write_ne (by omega) _ _

omit [Nonempty (Fin n)] in
theorem Space.degree (h : Space n d B) (hd : 0 < d) : Restore.degree d+3 ≤ B :=
  (Order.scale_bound (Restore.large hd) h.power).2.2.2.2.2.2.2.1

omit [Nonempty (Fin n)] in
theorem Space.levels (h : Space n d B) (hd : 0 < d) : Parameters.classes (Restore.degree d) ≤ B :=
  (Order.scale_bound (Restore.large hd) h.power).2.2.2.2.2.2.2.2

omit [Nonempty (Fin n)] in
theorem Space.recip (h : Space n d B) (hd : 0 < d) : q d ≤ B :=
  (Order.scale_bound (Restore.large hd) h.power).2.1

theorem generate_run (X : Instance (Fin n)) (hd : 0 < d) (h : Space n d B) :
    ∃ t, Runs B (data X d) generate Order.blank t (genCost d) ∧ Params d t ∧
      Order.Frame Order.blank t := by
  have ha := Restore.large hd
  have hb := h.power
  have hc := h.degree hd
  obtain ⟨_,_,hs,_⟩ := Order.scale_bound ha hb
  obtain ⟨u,hu,hu',fu⟩ := Order.begin_frame (m := Order.blank) (param (X := X)) ha hb (precision_eq d).symm
  obtain ⟨v,hv,hv',fv⟩ := Order.counts_frame (data X d) hu' hs (by omega)
  obtain ⟨w,hw,hw',hwq,fw⟩ := Order.end_frame (data X d) hv' ha hb
  have hd' : 1*(q d)^18 ≤ B := by have := h.count;unfold rows at this;omega
  obtain ⟨t,ht,ht',ft⟩ := Order.multiply_run (data X d) 18 1 18 hwq (positive hd) hd' (by omega)
  rw [one_mul] at ht'
  refine ⟨_,hu.seq (hv.seq (hw.seq ht)),⟨?_,?_,?_,ht',?_⟩,fu.trans (fv.trans (fw.trans ?_))⟩
  · exact (ft _ (by decide) (by decide)).trans hw'.1
  · exact (ft _ (by decide) (by decide)).trans hw'.2.1
  · exact (ft _ (by decide) (by decide)).trans hw'.2.2
  · exact (ft _ (by decide) (by decide)).trans hwq
  intro i hi hj
  exact ft _ (by omega) hj

end DSA.RAM.Peak.Init
