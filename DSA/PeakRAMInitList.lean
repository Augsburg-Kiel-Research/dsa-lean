/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMInitRows
@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block
set_option maxRecDepth 8192

open Machine.SweepTape

variable {n d B j : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t u : Mem}

def checkTiny := branch .equal (.get (addr 31 (reg 42))) (E.lit 0)
def selectTiny := select 0 10 16 43 checkTiny
def tiny (X : Instance (Fin n)) (d : ℕ) (i : Fin n) : Bool := decide (Nominal.observed X d i = 0)

theorem filtered (X : Instance (Fin n)) (hd : 0 < d) :
    (List.finRange n).filter (tiny X d) =
      (ordered (Restore.selected X d)).map Subtype.val := by
  have he : (ordered (Restore.selected X d)).map Subtype.val = (Restore.selected X d).sort := by
    simp [Machine.SweepTape.ordered]
  rw [he]
  apply List.SortedLT.eq_of_mem_iff _ (Finset.sortedLT_sort _)
  · intro i
    simp [tiny,Nominal.zero X hd]
  exact List.sortedLT_iff_pairwise.mpr ((List.sortedLT_iff_pairwise.mp
    (List.sortedLT_finRange n)).filter _)

theorem select_run (hd : 0 < d) (h : Space n d B) (hn : m 10 = n) (hr : ∀ i, Row X d i m) :
    ∃ t, Runs B (data X d) selectTiny m t (selectCost n 1) ∧ Area (Pass 16 43 n) m t ∧
      Column t 16 43 (subtag (Restore.selected X d)) (ordered (Restore.selected X d)) := by
  have hb := h.jobs
  have hl : Lane 0 10 16 43 := by constructor <;> decide
  have ha : ArrayOf m 0 Fin.valEmbedding (List.finRange n) := by
    intro i hi
    have hh : i < n := by simpa using hi
    simpa using (hr ⟨i,hh⟩).tag
  have hc : Decides B (data X d) m Fin.valEmbedding (List.finRange n) 16 43
      checkTiny (tiny X d) 1 := by
    intro t ht i _ hi
    have he := (ht _ (Pass.col (by decide : 31 < 32) (by decide) (by decide)
      (by decide) i.val _)).trans (hr i).screen
    exact (((at_loc (register hi) 31).get he).equal (lit 0)).congr (by simp [tiny])
  have ht (i : Fin n) (_ : i ∈ List.finRange n) : Fin.valEmbedding i ≤ B := by
    change i.val ≤ B;omega
  obtain ⟨t,hs,hk⟩ := select_spec (data X d) hl (by simpa using hn) ha ht
    (by simp;omega) hc
  obtain ⟨hf,he,ho⟩ := hk
  rw [List.length_finRange] at hs hf
  rw [filtered X hd,List.length_map] at he
  rw [filtered X hd] at ho
  refine ⟨_,hs,hf,he,?_⟩
  intro i hi
  have hv := ho i (by simpa using hi)
  rw [List.getElem_map] at hv
  exact hv

structure Preserved (n : ℕ) (m u : Mem) : Prop where
  reg : ∀ i, i < 128 → (i < 40 ∨ 43 < i) → u i = m i
  mass : ∀ i, u (loc 24 i) = m (loc 24 i)
  tail : ∀ i, 128+32*n ≤ i → u i = m i

omit [Nonempty (Fin n)] in
theorem preserve (a : Area (touched n) m t) (b : Area (Pass 16 43 n) t u) : Preserved n m u := by
  constructor
  · intro i hi hh
    exact (b i (Pass.reg hi (by omega) (by omega) (by omega))).trans (a i (unaffected hi (by omega)))
  · intro i
    apply (b _ (Pass.col (by decide) (by decide) (by decide) (by decide) i _)).trans
    apply a
    rintro (he|⟨j,_,hj⟩)
    · unfold loc at he;omega
    unfold fields loc at hj
    omega
  intro i hi
  apply (b _ ?_).trans (a _ ?_)
  · rintro (he|he|he|⟨k,hk,h⟩) <;> first | omega | unfold loc at h;omega
  rintro (he|⟨k,hk,h⟩)
  · omega
  unfold fields loc at h
  omega

theorem Row.after {i : Fin n} (r : Row X d i t) (b : Area (Pass 16 43 n) t u) : Row X d i u :=
  ⟨(b _ (Pass.col (by decide) (by decide) (by decide) (by decide) _ _)).trans r.height,
    (b _ (Pass.col (by decide) (by decide) (by decide) (by decide) _ _)).trans r.start,
    (b _ (Pass.col (by decide) (by decide) (by decide) (by decide) _ _)).trans r.stop,
    (b _ (Pass.col (by decide) (by decide) (by decide) (by decide) _ _)).trans r.screen,
    (b _ (Pass.col (by decide) (by decide) (by decide) (by decide) _ _)).trans r.tag⟩

omit [Nonempty (Fin n)] in
theorem Preserved.header (p : Preserved n m u) (a : HeaderState X d B m) :
    HeaderState X d B u := a.keep fun j hj => p.reg j (by omega) (by omega)

theorem Preserved.persistent (p : Preserved n m u) (a : HeaderState X d B m) (r : ∀ i, Row X d i u) :
    Nominal.Persistent X d (unit n) u := by
  have h := p.header a
  exact ⟨h.count,h.width,h.height,h.peak,h.degree,h.recip,fun i => (r i).start,
    fun i => (r i).stop,fun i => (r i).screen⟩

theorem Preserved.input (p : Preserved n m u) (a : Initial X d B m) (r : ∀ i, Row X d i u)
    (hd : 0 < d) (h : Space n d B) : InputFields (config X hd h) u := by
  have hp := positive hd
  let P := Restore.multiplier X d
  refine ⟨?_,?_,?_,(p.header a.header).count,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [p.reg _ (by decide) (by decide),a.constants.row]
    exact row_code P hp
  · exact (p.reg _ (by decide) (by decide)).trans a.constants.scale
  · exact (p.reg _ (by decide) (by decide)).trans a.positions.time
  · rw [p.reg _ (by decide) (by decide),a.constants.cube]
    exact power_code P hp (by decide : 3 ≤ 18)
  · rw [p.reg _ (by decide) (by decide),a.constants.sixth]
    exact power_code P hp (by decide : 6 ≤ 18)
  · rw [p.reg _ (by decide) (by decide),a.constants.level]
    have hx := power_code P hp (by decide : 1 ≤ 18)
    rw [pow_one] at hx
    exact hx
  · rw [p.reg _ (by decide) (by decide),a.constants.mark]
    exact threshold_code P hp
  · exact (p.reg _ (by decide) (by decide)).trans a.positions.rows
  · exact (p.reg _ (by decide) (by decide)).trans a.positions.base
  · intro i
    change Code (unit n) (↑(Near.left X i.val)) (u (loc 3 i.val.val))
    rw [(r i.val).start,Code,Nat.cast_mul]
  · intro i
    change Code (unit n) (↑(Near.right X i.val)) (u (loc 4 i.val.val))
    rw [(r i.val).stop,Code,Nat.cast_mul]
  · intro i
    change Code (factor X d) ((Reduction.inPeakUnits (Near.compact X d)).height i.val)
      (u (loc 2 i.val.val))
    rw [(r i.val).height,normalized (Near.compact_integral X d)]
    exact height_code (Restore.multiplier_pos X d) _ _
  intro i
  change u (loc 4 i.val.val) ≤ horizon n
  rw [(r i.val).stop];exact end_le X i.val

end DSA.RAM.Peak.Init
