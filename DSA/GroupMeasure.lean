/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupObserve

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ}

def measured (X : Instance ι) (α p : ℚ) (xs : List ι) :=
  ((xs.filter fun i => decide (event X α i ≤ p)).map X.height).sum

theorem measured_step (h : i < xs.length) :
    measured X α p (xs.take (i+1)) = measured X α p (xs.take i) +
      if event X α xs[i] ≤ p then X.height xs[i] else 0 := by
  rw [List.take_succ_eq_append_getElem h,measured,List.filter_append,List.map_append,List.sum_append]
  by_cases hh : event X α xs[i] ≤ p <;> simp [measured,hh]

theorem measured_le (X : Instance ι) (α p : ℚ) (xs : List ι) :
    measured X α p xs ≤ (xs.map X.height).sum := by
  induction xs with
  | nil => simp [measured]
  | cons i xs ih =>
    unfold measured at *
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons]
      exact add_le_add_right ih _
    · exact ih.trans (le_add_of_nonneg_left (X.pos _).le)

theorem Changes.fits (h : Changes X tag α xs s w B m)
    (hc : Code s (measured X α p (xs.take i)) j) : j ≤ B := by
  have ht := measured_le X α p (xs.take i)
  have he : ((xs.take i).map X.height).sum + ((xs.drop i).map X.height).sum =
      (xs.map X.height).sum := by rw [← List.sum_append,← List.map_append,List.take_append_drop]
  have hn : 0 ≤ ((xs.drop i).map X.height).sum := List.sum_nonneg fun x hx => by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    exact (X.pos _).le
  have hx : measured X α p (xs.take i) ≤ (xs.map X.height).sum :=
    ht.trans ((le_add_of_nonneg_right hn).trans_eq he)
  apply (Nat.cast_le (α := ℚ)).mp
  rw [← show (s:ℚ)*_ = j from hc]
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans h.room

def addIfSeen := seen (set (.lit 36) (reg 36 + movingData 2)) .skip

theorem Changes.update (I : Words) (h : Changes X tag α xs s w B m)
    (he : m 37 = i) (hi : i < xs.length) (hx : Code w p (m 35))
    (hc : Code s (measured X α p (xs.take i)) (m 36)) :
    ∃ n, Runs B I addIfSeen m n 5 ∧ Writes 36 36 m n ∧
      Code s (measured X α p (xs.take (i+1))) (n 36) := by
  obtain ⟨hcheck,hread⟩ := h.check I he hi hx
  by_cases hp : event X α xs[i] ≤ p
  · have hh := hc.add (h.height _ (List.getElem_mem hi))
    rw [← show measured X α p (xs.take (i+1)) =
      measured X α p (xs.take i) + X.height xs[i] by rw [measured_step hi,ite_eq_left hp]] at hh
    have hu := ((register (rfl : m 36 = m 36)).add hread).assign 36 (h.fits hh)
    have hv := hcheck.use (d := .skip) hp hu
    refine ⟨_,hv,(Writes.refl m 36 36).set _ le_rfl le_rfl,?_⟩
    rw [write_eq]
    exact hh
  · have hv := hcheck.miss (c := set (.lit 36) (reg 36 + movingData 2)) hp
      ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 1))
    refine ⟨_,hv,Writes.refl m 36 36,?_⟩
    rw [measured_step hi,ite_eq_right hp,add_zero]
    exact hc

end DSA.RAM.Grouping
