/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMNominalLabels

@[expose] public section

namespace DSA.RAM.Peak.Nominal
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

open Restore Reduction

variable {n d b w : ℕ} [Nonempty (Fin n)] {X : Instance (Fin n)}
    {γ : Type} [Fintype γ] {Y : Instance γ}

def boxHeight (d : ℕ) := integerHeight (Restore.degree d) ((tolerance d)^18)

structure Fractions (l : Layout X d Y) where
  num : ↥(Restore.selected X d) → ℕ
  den : ↥(Restore.selected X d) → ℕ
  pos : ∀ i, 0 < den i
  exact : ∀ i, l.offset i = (num i:ℚ)/den i

variable {l : Layout X d Y} {hd : 0 < d} {e : γ ≃ Fin b}

def Fractions.upper (f : Fractions l) (i : Fin n) :=
  if h : i ∈ Restore.selected X d then f.num ⟨i,h⟩ else 0
def Fractions.lower (f : Fractions l) (i : Fin n) :=
  if h : i ∈ Restore.selected X d then f.den ⟨i,h⟩ else 1

omit [Fintype γ] in
theorem Fractions.positive (f : Fractions l) (i : Fin n) : 0 < f.lower i := by
  unfold lower
  split
  · exact f.pos _
  decide

omit [Fintype γ] in
theorem Fractions.value (f : Fractions l) (i : Fin n) :
    offset l i = (f.upper i:ℚ)/f.lower i := by
  unfold upper lower
  by_cases hi : i ∈ Restore.selected X d
  · rw [dite_eq_left hi,dite_eq_left hi]
    unfold Reduction.offset
    rw [dite_eq_left ((mem_small (X := Restore.normalized X d) (D := Restore.degree d)).mp hi)]
    exact f.exact ⟨i,hi⟩
  rw [dite_eq_right hi,dite_eq_right hi]
  unfold Reduction.offset
  have hh : ¬ (Restore.normalized X d).height i ≤ Parameters.tiny (Restore.degree d) :=
    fun h => hi (mem_small.mpr h)
  rw [dite_eq_right hh]
  simp

noncomputable def encoding (hd : 0 < d) (f : Fractions l) (e : γ ≃ Fin b) :
    Encoding X d (packet hd l e) :=
  Restore.pairs _ _ _ f.upper f.lower f.positive f.value

noncomputable def table (hd : 0 < d) (f : Fractions l) (e : γ ≃ Fin b) (w : ℕ) :
    Table n b (size X d b) where
  w := w
  p := multiplier X d
  D := Restore.degree d
  q := reciprocal (Restore.degree d)
  boxHeight := boxHeight d
  l := Near.left X
  r := Near.right X
  h := observed X d
  boxL k := ⌊Y.start (e.symm k)⌋₊
  boxR k := ⌊Y.stop (e.symm k)⌋₊
  owner i := ((packet hd l e).owner i).val
  num := f.upper
  den := f.lower
  left k := ⌊(packet hd l e).Z.start k⌋₊
  right k := ⌊(packet hd l e).Z.stop k⌋₊
  height k := integerHeight (Restore.degree d) ((packet hd l e).Z.height k)

theorem box_rows (hc : Compressed X d Y) (j : γ) :
    (∃ i : Fin n, Y.start j = (Near.left X i:ℚ)) ∧
    (∃ i : Fin n, Y.stop j = (Near.right X i:ℚ)) := by
  obtain ⟨i,_,ha⟩ := hc.starts j
  obtain ⟨k,_,hb⟩ := hc.stops j
  exact ⟨⟨i,ha⟩,⟨k,hb⟩⟩

theorem rows (hd : 0 < d) (l : Layout X d Y) (e : γ ≃ Fin b) (hc : Compressed X d Y)
    (k : Fin (size X d b)) :
    (∃ i : Fin n, (packet hd l e).Z.start k = (Near.left X i:ℚ)) ∧
    (∃ i : Fin n, (packet hd l e).Z.stop k = (Near.right X i:ℚ)) := by
  let L := ids X hd e
  change (∃ i, (objects _ _ Y).start (L.symm k) = (Near.left X i:ℚ)) ∧
    (∃ i, (objects _ _ Y).stop (L.symm k) = (Near.right X i:ℚ))
  rcases L.symm k with i|j
  · exact ⟨⟨i.val,rfl⟩,⟨i.val,rfl⟩⟩
  exact box_rows hc j

theorem rank_start (hc : Compressed X d Y) (f : Fractions l) (hd : 0 < d) (e : γ ≃ Fin b)
    (w : ℕ) (k : Fin (size X d b)) :
    (packet hd l e).Z.start k = ((table hd f e w).left k : ℚ) := by
  obtain ⟨i,hi⟩ := (rows hd l e hc k).1
  change _ = (↑⌊(packet hd l e).Z.start k⌋₊:ℚ)
  rw [hi,Nat.floor_natCast]

theorem rank_stop (hc : Compressed X d Y) (f : Fractions l) (hd : 0 < d) (e : γ ≃ Fin b)
    (w : ℕ) (k : Fin (size X d b)) :
    (packet hd l e).Z.stop k = ((table hd f e w).right k : ℚ) := by
  obtain ⟨i,hi⟩ := (rows hd l e hc k).2
  change _ = (↑⌊(packet hd l e).Z.stop k⌋₊:ℚ)
  rw [hi,Nat.floor_natCast]

end DSA.RAM.Peak.Nominal
