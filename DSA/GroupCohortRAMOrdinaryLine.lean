/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMOrdinaryStart

@[expose] public section

namespace DSA.RAM.Grouping.Catalogue
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {B : ℕ} {D : Data ι B} {m t u : Mem} {I : Words}
    {i j k v r d x : ℕ} {P Q : ℕ → Prop} {ys zs : List ι} {a b : ι}


theorem code_max {s : ℕ} {u v : ℚ} (h : Code s u i) (h' : Code s v j) (hs : 0 < s) :
    Code s (max u v) (max i j) := by
  rcases le_total u v with e|e
  · rw [max_eq_right e,max_eq_right ((h.le h' hs).mpr e)];exact h'
  · rw [max_eq_left e,max_eq_left ((h'.le h hs).mpr e)];exact h

def widenLeft := branch .lessEqual (attr 3) (lookup 5)
  (set (addr 5 owner) (attr 3)) (set (addr 5 owner) (lookup 5))
def widenRight := branch .lessEqual (lookup 6) (attr 4)
  (set (addr 6 owner) (attr 4)) (set (addr 6 owner) (lookup 6))
def increase := set (addr 7 owner) (lookup 7 + attr 2)
def gather := widenLeft ▷ widenRight ▷ increase

def lo (D : Data ι B) (m : Mem) (a : ι) :=
  min (m (loc 5 (D.group a))) (m (loc 3 (D.tag a)))
def hi (D : Data ι B) (m : Mem) (a : ι) :=
  max (m (loc 6 (D.group a))) (m (loc 4 (D.tag a)))
def wt (D : Data ι B) (m : Mem) (a : ι) := m (loc 7 (D.group a)) + m (loc 2 (D.tag a))

def lineSet (m : Mem) (j l h w : ℕ) :=
  write (write (write m (loc 5 j) l) (loc 6 j) h) (loc 7 j) w

def gathered (D : Data ι B) (m : Mem) (a : ι) :=
  lineSet m (D.group a) (lo D m a) (hi D m a) (wt D m a)

theorem lineSet_unchanged {l h w : ℕ} (h₁ : i ≠ loc 5 j) (h₂ : i ≠ loc 6 j)
    (h₃ : i ≠ loc 7 j) : lineSet m j l h w i = m i := by
  rw [lineSet,write_ne h₃,write_ne h₂,write_ne h₁]

theorem gather_left (I : Words) (h : Cursor D m a) (hb : m (loc 5 (D.group a)) ≤ D.h) :
    Runs B I widenLeft m (write m (loc 5 (D.group a)) (lo D m a)) 2 := by
  have hx := (at_loc (I := I) h.car 3).get rfl
  have hy := (at_loc (I := I) h.owner 5).get rfl
  have ht := hx.le hy
  by_cases hh : m (loc 3 (D.tag a)) ≤ m (loc 5 (D.group a))
  · have he := ht.use (d := set (addr 5 owner) (lookup 5)) hh
      ((at_loc h.owner 5).save hx ((h.input.starts _).trans D.high))
    rw [lo,min_eq_right hh]
    exact he
  · have he := ht.miss (c := set (addr 5 owner) (attr 3)) hh
      ((at_loc h.owner 5).save hy (hb.trans D.high))
    rw [lo,min_eq_left (le_of_not_ge hh)]
    exact he

theorem gather_right (I : Words) (h : Cursor D m a) (hb : m (loc 6 (D.group a)) ≤ D.h) :
    Runs B I widenRight m (write m (loc 6 (D.group a)) (hi D m a)) 2 := by
  have hx := (at_loc (I := I) h.owner 6).get rfl
  have hy := (at_loc (I := I) h.car 4).get rfl
  have ht := hx.le hy
  by_cases hh : m (loc 6 (D.group a)) ≤ m (loc 4 (D.tag a))
  · have he := ht.use (d := set (addr 6 owner) (lookup 6)) hh
      ((at_loc h.owner 6).save hy ((h.input.stops _).trans D.high))
    rw [hi,max_eq_right hh]
    exact he
  · have he := ht.miss (c := set (addr 6 owner) (attr 4)) hh
      ((at_loc h.owner 6).save hx (hb.trans D.high))
    rw [hi,max_eq_left (le_of_not_ge hh)]
    exact he

theorem wt_code (h : Cursor D m a) (g : Line D ys m (D.group a)) :
    Code D.s (D.sum (ys++[a]) (D.group a)) (wt D m a) := by
  rw [sum_step,ite_eq_left rfl]
  exact g.sum.add (h.input.weight _)

theorem gather_run (I : Words) (h : Cursor D m a) (g : Line D ys m (D.group a))
    (hy : (ys++[a]).Sublist D.xs) : Runs B I gather m (gathered D m a) 5 := by
  have hl := D.group_bound a
  have h₁ := gather_left I h g.bounded.1
  let m₁ := write m (loc 5 (D.group a)) (lo D m a)
  have hc := h.store (lo D m a) (by decide : 5 ≤ 5 ∧ 5 ≤ 14) hl
  have h₂ := gather_right I hc ((write_ne (by unfold loc;omega) _ _).le.trans g.bounded.2)
  have hh : hi D m₁ a = hi D m a := by
    unfold m₁ hi
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
  rw [show hi D (write m (loc 5 (D.group a)) (lo D m a)) a = _ from hh] at h₂
  have hd := hc.store (hi D m a) (by decide : 5 ≤ 6 ∧ 6 ≤ 14) hl
  let m₂ := write m₁ (loc 6 (D.group a)) (hi D m a)
  have he (d : ℕ) (hd : d = 7 ∨ d = 2) (i : ℕ) : m₂ (loc d i) = m (loc d i) := by
    unfold m₂ m₁
    rw [write_ne (by unfold loc;omega),write_ne (by unfold loc;omega)]
  have hs := ((at_loc (I := I) hd.owner 7).get (he _ (.inl rfl) _)).add
    ((at_loc hd.car 2).get (he _ (.inr rfl) _))
  have hb := (scaled D.scale (wt_code h g) (D.sum_le hy _)).trans D.unit
  have h₃ := (at_loc hd.owner 7).save hs hb
  have he' := h₁.seq (h₂.seq h₃)
  exact he'

theorem gathered_line (h : Cursor D m a) (g : Line D ys m j) : Line D (ys++[a]) (gathered D m a) j := by
  by_cases hj : D.group a = j
  · subst j
    constructor
    · rw [left_step,ite_eq_left rfl,gathered,lineSet,write_ne (by unfold loc;omega),
        write_ne (by unfold loc;omega),write_eq]
      exact g.left.min (h.input.start _) D.time
    · rw [right_step,ite_eq_left rfl,gathered,lineSet,write_ne (by unfold loc;omega),write_eq]
      exact code_max g.right (h.input.stop _) D.time
    · rw [gathered,lineSet,write_eq];exact wt_code h g
    · constructor
      · rw [gathered,lineSet,write_ne (by unfold loc;omega),write_ne (by unfold loc;omega),write_eq]
        exact (min_le_left _ _).trans g.bounded.1
      · rw [gathered,lineSet,write_ne (by unfold loc;omega),write_eq]
        exact max_le g.bounded.2 (h.input.stops _)
  · have he (d : ℕ) (hd : d < 32) : gathered D m a (loc d j) = m (loc d j) :=
      lineSet_unchanged (by unfold loc;omega) (by unfold loc;omega) (by unfold loc;omega)
    obtain ⟨hl,hr,hs,hb⟩ := g
    constructor <;> simp only [left_step,right_step,sum_step,ite_eq_right hj,he 5 (by decide),
      he 6 (by decide),he 7 (by decide)] <;> assumption

end DSA.RAM.Grouping.Catalogue
