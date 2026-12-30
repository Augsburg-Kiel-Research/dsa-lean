/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupLogRows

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

theorem recordMember_spec (I : Words) (h : Chunk Z m) (hm : Small B m)
    (hl : m 56 = Y.2.flatten.length) (ha : Strip m 29 (members Y)) :
    ∃ n, Runs B I recordMember m n (3*Z.2.flatten.length+2) ∧
      Area (logArea 29 (Y.2.flatten.length+Z.2.flatten.length)) m n ∧
      Strip n 29 (members (combine Y Z)) := by
  have he : (members Z).length = Z.2.flatten.length := List.length_map _
  have he' : (members Y).length = Y.2.flatten.length := List.length_map _
  rw [members_cat,← he,← he',← List.length_append]
  refine logField_spec (e := labelAt 7) I ha (hl.trans he'.symm) (h.total.trans he.symm)
    (by decide) (by decide) (by decide) (by decide)
    ((h.total.trans he.symm).symm.trans_le (hm 15)) (h.third.small hm) ?_
  intro u hu i hi hx
  exact (at_loc (register hx) 7).get ((logArea.key hu (by decide) (by decide) (by decide) i).trans
    (h.third i hi))

theorem recordGroup_spec (I : Words) (h : Chunk Z m) (hm : Small B m)
    (hl : m 56 = Y.2.flatten.length) (hy : m 55 = Y.2.length)
    (ha : Strip m 30 (numberOf Y)) (hb : Y.2.length+Z.2.length ≤ B) :
    ∃ n, Runs B I recordGroup m n (3*Z.2.flatten.length+2) ∧
      Area (logArea 30 (Y.2.flatten.length+Z.2.flatten.length)) m n ∧
      Strip n 30 (numberOf (combine Y Z)) := by
  let values := (numberOf Z).map (fun i => Y.2.length+i)
  have he : values.length = Z.2.flatten.length :=
    (List.length_map _).trans (Cohort.numbers_length _ _)
  have he' : (numberOf Y).length = Y.2.flatten.length := Cohort.numbers_length _ _
  rw [number_cat,← he,← he',← List.length_append]
  refine logField_spec (zs := values) (e := reg 55+labelAt 8) I ha
    (hl.trans he'.symm) (h.total.trans he.symm)
    (by decide) (by decide) (by decide) (by decide)
    ((h.total.trans he.symm).symm.trans_le (hm 15)) ?_ ?_
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    have := numbers_upper Z.2 0 i hi
    omega
  · intro u hu i hi hx
    have h' := h.keep hu (by decide) (by decide)
    have ht := register (B := B) (I := I)
      ((logArea.cursor hu (by decide : 55 < 128) (by decide)).trans hy)
    have hi' : i < (numberOf Z).length := by simpa only [values,List.length_map] using hi
    have hr := ht.add ((at_loc (register hx) 8).get (h'.fourth i hi'))
    simpa only [values,List.getElem_map,labelAt] using hr

end DSA.RAM.Grouping
