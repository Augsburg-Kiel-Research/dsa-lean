/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupGather

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ} {b r e g : ℕ} {ys : List ι} {f : ι → ℕ} {mass : ℕ → ℚ}

theorem Loads.add (I : Words) (h : Loads X tag xs f mass s k B a b m)
    (l : Gathering a b d) (hi : i < xs.length) (he : m 51 = i)
    (hu : Vector m d k s (collect X f mass (xs.take i))) :
    ∃ n, Runs B I (addLoad a d) m n 1 ∧ Area (moved (loc d) k) m n ∧
      n 51 = i ∧ Vector n d k s (collect X f mass (xs.take (i+1))) := by
  let j := f xs[i]
  let r := collect X f mass (xs.take i)
  have hj : j < k := h.bound _ (List.getElem_mem hi)
  have hc := (hu j hj).add (h.heights _ (List.getElem_mem hi))
  have hh : r j + X.height xs[i] ≤ mass j + (xs.map X.height).sum := by
    have := collect_prefix X f mass xs (i+1) j
    rw [collect_take _ _ _ hi,Function.update_self] at this
    exact this
  have hb : m (loc d j) + m (loc 2 (tag xs[i])) ≤ B := by
    apply (Nat.cast_le (α := ℚ)).mp
    unfold Code at hc
    rw [← hc]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (h.room _ hj)
  have ht := (at_loc (register (B := B) (I := I) he) a).get (h.col.arr i hi)
  have hr := (at_loc ht 1).get (h.rows _ (List.getElem_mem hi))
  have ha := at_loc hr d
  have hw := ha.save ((ha.get rfl).add ((at_loc ht 2).get rfl)) hb l.index l.plus
  refine ⟨_,hw,(Area.refl _ m).set _ (.inr ⟨_,hj,rfl⟩),
    (write_ne (by unfold loc;omega : 51 ≠ loc d j) ..).trans he,?_⟩
  rw [collect_take _ _ _ hi]
  exact hu.add hj (h.heights _ (List.getElem_mem hi))

theorem gather_spec (I : Words) (h : Loads X tag xs f mass s k B a b m)
    (l : Gathering a b d) (hu : Vector m d k s mass) :
    ∃ n, Runs B I (gather a b d) m n (3*xs.length+2) ∧ Area (moved (loc d) k) m n ∧
      Vector n d k s (collect X f mass xs) := by
  let R (i : ℕ) (u : Mem) := u 51 = i ∧ Area (moved (loc d) k) m u ∧
    Vector u d k s (collect X f mass (xs.take i))
  have init : R 0 (write m 51 0) := by
    refine ⟨write_eq ..,(Area.refl _ m).set _ (Or.inl rfl),?_⟩
    rw [List.take_zero]
    exact hu.set (by decide) _
  have bound (j : ℕ) (_ : j ≤ xs.length) (v : Mem) (hv : R j v) :
      v 51 = j ∧ Term B I v (reg b) xs.length :=
    ⟨hv.1,register (h.keep l hv.2.1).col.len⟩
  have step (i : ℕ) (hi : i < xs.length) (u : Mem) (hr : R i u) :
      ∃ v, Runs B I (addLoad a d) u v 1 ∧ v 51 = i ∧ R (i+1) (write v 51 (i+1)) := by
    obtain ⟨v,hv,hw,he,hp⟩ := (h.keep l hr.2.1).add I l hi hr.1 hr.2.2
    exact ⟨v,hv,he,write_eq ..,(hr.2.1.trans hw).set _ (Or.inl rfl),hp.set (by decide) _⟩
  obtain ⟨v,hv,_,hw,he⟩ := scanning R bound h.short step init (fb := l.length)
  rw [List.take_length] at he
  exact ⟨v,hv.weaken (by omega),hw,he⟩

end DSA.RAM.Grouping
