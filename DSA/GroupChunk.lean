/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupAppend

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {m n v : Mem} {I : Words}
    {s B i j k l a d r H w : ℕ} {R N : ℕ} {tag : ι ↪ ℕ} {xs rs : List ι}
    {P Q P' Q' : ℕ → Prop} {α β p : ℚ}
open DSA.Machine.Boxing (Item Entry item)
open DSA.Machine.Boxing.Outer (Answer combine)
open DSA.Machine.Tiny.Forest (answer)
variable {Y Z : Answer} {gs : List (List ι)} {f : ι → ℕ}
variable {ys zs : List ℕ} {b : ℕ} {F : ℕ → ℕ} {e : E}

structure Chunk (Z : Answer) (m : Mem) : Prop where
  residual : m 5 = Z.1.length
  groups : m 14 = Z.2.length
  total : m 15 = Z.2.flatten.length
  first : Strip m 5 (markers Z)
  second : ∀ i (hi : i < Z.1.length), m (loc 1 (Z.1[i].1.2)) = Z.1[i].2
  third : Strip m 7 (members Z)
  fourth : Strip m 8 (numberOf Z)

theorem chunk (h : Cohort.Output tag rs gs m)
    (he : ∀ i ∈ rs, m (loc 1 (tag i)) = f i) : Chunk (answer X tag rs gs f) m := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [answer,Machine.Tiny.entries,List.length_map] using h.length
  · simpa only [answer,List.length_map] using h.count
  · simpa only [answer,← List.map_flatten,List.length_map] using h.total
  · intro j hj
    have hu : j < rs.length := by simpa [markers,answer,Machine.Tiny.entries] using hj
    simpa [markers,answer,Machine.Tiny.entries,item] using h.rows j hu
  · intro j hj
    have hu : j < rs.length := by simpa [answer,Machine.Tiny.entries] using hj
    simpa [answer,Machine.Tiny.entries,item] using he rs[j] (List.getElem_mem hu)
  · intro j hj
    have hu : j < gs.flatten.length := by simpa [members,answer,← List.map_flatten] using hj
    simpa [members,answer,item,← List.map_flatten] using h.labels j hu
  · unfold numberOf answer
    simp only [numbers_map]
    exact h.numbers

theorem Chunk.keep (h : Chunk Z m) (hr : Area (logArea d k) m n)
    (hd : 27 ≤ d) (hd' : d < 32) : Chunk Z n := by
  refine ⟨(hr 5 (moved.reg _ _ (by decide) (by decide))).trans h.residual,
    (hr 14 (moved.reg _ _ (by decide) (by decide))).trans h.groups,
    (hr 15 (moved.reg _ _ (by decide) (by decide))).trans h.total,
    h.first.move hr (by decide) hd' (by omega),?_,
    h.third.move hr (by decide) hd' (by omega),h.fourth.move hr (by decide) hd' (by omega)⟩
  intro i hi
  rw [hr _ (moved.col hd' (by decide) (by omega) _ _)]
  exact h.second i hi

theorem Chunk.markers (h : Chunk Z m) (i : ℕ) (hi : i < Z.1.length) :
    m (loc 5 i) = Z.1[i].1.2 := by
  simpa [Grouping.markers] using h.first i (by simp [Grouping.markers,hi])

theorem Chunk.members (h : Chunk Z m) (i : ℕ) (hi : i < Z.2.flatten.length) :
    m (loc 7 i) = Z.2.flatten[i].2 := by
  simpa only [Grouping.members,List.getElem_map] using h.third i (by rw [Grouping.members,List.length_map];exact hi)

theorem Strip.small (h : Strip m d ys) (hm : Small B m) : ∀ y ∈ ys, y ≤ B := by
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
  rw [← h i hi]
  exact hm _

end DSA.RAM.Grouping
