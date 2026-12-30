/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupChunk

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

def recordTag := logField 27 54 5 (labelAt 5)
def recordRow := logField 28 54 5 (rowAt 5)
def recordMember := logField 29 56 15 (labelAt 7)
def recordGroup := logField 30 56 15 (reg 55+labelAt 8)

theorem logArea.cursor (h : Area (logArea d k) m n) (hb : b < 128) (hb' : b ≠ 51) :
    n b = m b := h b (moved.reg _ _ hb hb')

theorem logArea.key (h : Area (logArea d k) m n) (ha : a < 32)
    (hd : d < 32) (he : a ≠ d) (i : ℕ) :
    n (loc a i) = m (loc a i) := h _ (moved.col hd ha he _ _)

theorem recordTag_spec (I : Words) (h : Chunk Z m) (hm : Small B m)
    (hl : m 54 = Y.1.length) (ha : Strip m 27 (markers Y)) :
    ∃ n, Runs B I recordTag m n (3*Z.1.length+2) ∧
      Area (logArea 27 (Y.1.length+Z.1.length)) m n ∧ Strip n 27 (markers (combine Y Z)) := by
  have he : (markers Z).length = Z.1.length := List.length_map _
  have he' : (markers Y).length = Y.1.length := List.length_map _
  rw [markers_cat,← he,← he',← List.length_append]
  refine logField_spec (e := labelAt 5) I ha (hl.trans he'.symm) (h.residual.trans he.symm)
    (by decide) (by decide) (by decide) (by decide)
    ((h.residual.trans he.symm).symm.trans_le (hm 5)) (h.first.small hm) ?_
  intro u hu i hi hx
  exact (at_loc (register hx) 5).get ((logArea.key hu (by decide) (by decide) (by decide) i).trans
    (h.first i hi))

theorem recordRow_spec (I : Words) (h : Chunk Z m) (hm : Small B m)
    (hl : m 54 = Y.1.length) (ha : Strip m 28 (placement Y)) :
    ∃ n, Runs B I recordRow m n (3*Z.1.length+2) ∧
      Area (logArea 28 (Y.1.length+Z.1.length)) m n ∧ Strip n 28 (placement (combine Y Z)) := by
  have he : (placement Z).length = Z.1.length := List.length_map _
  have he' : (placement Y).length = Y.1.length := List.length_map _
  rw [placement_cat,← he,← he',← List.length_append]
  refine logField_spec (e := rowAt 5) I ha (hl.trans he'.symm) (h.residual.trans he.symm)
    (by decide) (by decide) (by decide) (by decide) ((h.residual.trans he.symm).symm.trans_le (hm 5)) ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hj
    have hg := h.second i (hi.trans_eq he)
    simpa only [placement,List.getElem_map] using (hg.symm.trans_le (hm _))
  · intro u hu i hi hx
    have h' := h.keep hu (by decide) (by decide)
    have hv := hi.trans_eq he
    have hp := (at_loc (register (B := B) (I := I) hx) 5).get (h'.markers i hv)
    simpa only [placement,List.getElem_map,rowAt,labelAt] using (at_loc hp 1).get (h'.second i hv)

end DSA.RAM.Grouping
