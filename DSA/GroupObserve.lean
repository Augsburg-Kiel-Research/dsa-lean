/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupBisect

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ}

def decode (w x : ℕ) := (x:ℚ)/w

theorem decode_code (hw : 0 < w) (x : ℕ) : Code w (decode w x) x := by
  unfold Code decode
  field_simp

structure Changes (X : Instance ι) (tag : ι ↪ ℕ) (α : ℚ)
    (xs : List ι) (s w B : ℕ) (m : Mem) : Prop where
  scale : 0 < s
  unit : 0 < w
  low : Code w α (m 30)
  count : m 34 = xs.length
  short : xs.length ≤ B
  order : ∀ i (hi : i < xs.length), m (loc 15 i) = tag xs[i]
  start : ∀ i ∈ xs, Code w (X.start i) (m (loc 3 (tag i)))
  stop : ∀ i ∈ xs, Code w (X.stop i) (m (loc 4 (tag i)))
  height : ∀ i ∈ xs, Code s (X.height i) (m (loc 2 (tag i)))
  room : (s:ℚ)*(xs.map X.height).sum ≤ B

theorem Changes.keep (h : Changes X tag α xs s w B m) (hr : Writes 35 40 m n) :
    Changes X tag α xs s w B n := by
  refine ⟨h.scale,h.unit,?_,(hr 34 (by omega)).trans h.count,h.short,?_,?_,?_,?_,h.room⟩
  · rw [hr 30 (by omega)];exact h.low
  · intro j hj
    rw [hr (loc 15 j) (by unfold loc;omega)]
    exact h.order j hj
  · intro i hi
    rw [hr (loc 3 _) (by unfold loc;omega)]
    exact h.start i hi
  · intro i hi
    rw [hr (loc 4 _) (by unfold loc;omega)]
    exact h.stop i hi
  · intro i hi
    rw [hr (loc 2 _) (by unfold loc;omega)]
    exact h.height i hi

def movingLabel := E.get (addr 15 (reg 37))
def movingData (j : ℕ) := E.get (addr j movingLabel)
def seen :=
  disjunction
    (conjunction (branch .lessEqual (movingData 3) (reg 30))
      (branch .lessEqual (movingData 4) (reg 35)))
    (conjunction (branch .less (reg 30) (movingData 3))
      (branch .lessEqual (movingData 3) (reg 35)))

theorem Changes.check (I : Words) (h : Changes X tag α xs s w B m)
    (he : m 37 = i) (hi : i < xs.length) (hx : Code w p (m 35)) :
    Checks B I m seen (event X α xs[i] ≤ p) 4 ∧
    Term B I m (movingData 2) (m (loc 2 (tag xs[i]))) := by
  have ht := (at_loc (register (B := B) (I := I) he) 15).get (h.order i hi)
  have hl := (at_loc ht 3).get (rfl : m (loc 3 (tag xs[i])) = _)
  have hr := (at_loc ht 4).get (rfl : m (loc 4 (tag xs[i])) = _)
  have ha := register (B := B) (I := I) (rfl : m 30 = m 30)
  have hb := register (B := B) (I := I) (rfl : m 35 = m 35)
  have hh := ((hl.le ha).and (hr.le hb)).or ((ha.lt hl).and (hl.le hb))
  have hs := h.start _ (List.getElem_mem hi)
  have hf := h.stop _ (List.getElem_mem hi)
  refine ⟨hh.congr ?_,(at_loc ht 2).get rfl⟩
  rw [hs.le h.low h.unit,hf.le hx h.unit,h.low.lt hs h.unit,hs.le hx h.unit,event]
  split <;> simp_all only [not_le,or_iff_not_imp_left] <;> grind

end DSA.RAM.Grouping
