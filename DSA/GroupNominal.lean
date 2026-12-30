/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCoordinates
public import DSA.PeakRAMInitConfig

@[expose] public section

namespace DSA.RAM.Peak.Init
open Exact Grouping Grouping.Frames Machine.SweepTape
open scoped DSA.RAM.Block

variable {n d B : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)} {m t : Mem} {hd : 0 < d}
    {h : Space n d B} {I : Words} {ε : ℚ}

omit [Nonempty (Fin n)] in
theorem tag_order (s : Finset (Fin n)) :
    (ordered s).Pairwise (fun i j => subtag s i < subtag s j) := by
  have ht : ((ordered s).map Subtype.val).Pairwise (· < ·) := by
    simpa [Machine.SweepTape.ordered] using s.sortedLT_sort.pairwise
  have he := List.pairwise_map.mp ht
  exact he

theorem Post.start (p : Post X hd h m) (hm : Small B m) :
    RootInput (config X hd h) (ordered (Restore.selected X d)) (2*n) m :=
  ⟨rfl,rfl,h.stack,tag_order _,ordered_all _,Restore.domain _ _,
    ⟨hm,p.input,Journal.zero p.first p.second p.third,p.free,p.pointer,p.outside⟩,p.loaded⟩

theorem Post.grouped (p : Post X hd h m) (hm : Small B m) (hv : Exact.Valid B I) :
    ∃ t, Runs B I stage m t (stageTime (config X hd h)) ∧ Stable n m t ∧
      ∃ F : Roster (config X hd h), Staged F t :=
  stage_spec (p.start hm) hv h.aux

theorem persist (p : Nominal.Persistent X d (unit n) m) (ha : Stable n m t) :
    Nominal.Persistent X d (unit n) t := by
  refine ⟨ha.jobs.trans p.jobs,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (ha.reg 60 (by decide) (by decide)).trans p.scale
  · exact (ha.reg 61 (by decide) (by decide)).trans p.common
  · exact (ha.reg 62 (by decide) (by decide)).trans p.peak
  · exact (ha.reg 63 (by decide) (by decide)).trans p.degree
  · exact (ha.reg 64 (by decide) (by decide)).trans p.reciprocal
  · exact fun i => (ha.col 3 (by unfold protectedCol;decide) _ i.isLt).trans (p.starts i)
  · exact fun i => (ha.col 4 (by unfold protectedCol;decide) _ i.isLt).trans (p.stops i)
  · exact fun i => (ha.col 31 (by unfold protectedCol;decide) _ i.isLt).trans (p.code i)

variable {F : Roster (config X hd h)}

theorem compressed (F : Roster (config X hd h)) :
    Nominal.Compressed X d F.boxes :=
  Restore.subtype_compressed (Restore.tolerance_pos hd) F.compressed

theorem catalogue (p : Packed F m) :
    ∃ (l : Nominal.Layout X d F.boxes) (u : Nominal.Fractions l), ∃ e,
      Nominal.Catalogue u (b := m 5) e (unit n) m := by
  obtain ⟨l,e,hc⟩ := p.positions
  let l' : Nominal.Layout X d F.boxes :=
    Reduction.liftLayout (Restore.subtype_expansion (Restore.tolerance_pos hd) l)
  let f : Nominal.Fractions l' :=
    ⟨fun i => m (loc 11 i.val.val),fun i => m (loc 10 i.val.val),
      fun i => hc.pos (Restore.atUniv i),by
        intro i
        have hp : 0 < m (loc 10 i.val.val) := hc.pos (Restore.atUniv i)
        rw [eq_div_iff (by positivity),mul_comm]
        exact hc.relative (Restore.atUniv i)⟩
  refine ⟨l',f,e,rfl,?_,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro j
    have hh := hc.start j
    rw [zero_add] at hh
    exact hh
  · intro j
    have hh := hc.stop j
    rw [zero_add] at hh
    exact hh
  · intro i
    exact (hc.host (Restore.atUniv i)).trans (zero_add _)

end DSA.RAM.Peak.Init
