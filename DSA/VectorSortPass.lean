/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.VectorSortState

@[expose] public section

/-!
# Stable collection of one digit

An entry is appended exactly if its digit is the desired one.
The source stays intact. The proof permits an earlier bucket in
the output and checks that every actual append stays in bounds.
-/

namespace DSA.RAM.Exact.VectorSort
open Block Term
open scoped DSA.RAM.Block

variable {B : ℕ} {D : Params B} {m s t : Mem} {p i j b : ℕ}
    {xs ys : List ℕ} {I : Words}

structure Collected (D : Params B) (s : Mem) (p : ℕ) (xs ys : List ℕ) (m : Mem) : Prop where
  base : Base D s m
  stage : m 99 = p
  input : Arr m (D.a+D.n) xs
  count : m 101 = ys.length
  done : Arr m (D.a+D.n+D.n) ys

theorem Collected.cursor (h : Collected D s p xs ys m) (j : ℕ) :
    Collected D s p xs ys (write m 100 j) := by
  have := D.room
  exact ⟨h.base.write _ (Or.inl (by decide)),(write_ne (by decide) _ _).trans h.stage,
    h.input.write _ _ (by omega),(write_ne (by decide) _ _).trans h.count,
    h.done.write _ _ (by omega)⟩

def emit := set output selected ▷ inc 101

def choose (b : ℕ) := branch .equal current (.lit b) emit .skip

def collect (b : ℕ) := scan 100 (reg 97) (choose b)

def collectCost (n : ℕ) := 1+(n*((1+(1+1))+1+1)+1)

theorem Collected.emit (I : Words) (h : Collected D s p xs ys m) (hj : m 100 = j)
    (hi : j < xs.length) (hx : xs.Perm (List.range D.n)) (hc : ys.length < D.n) :
    ∃ t, Runs B I emit m t (1+1) ∧ t 100 = j ∧ Collected D s p xs (ys++[xs[j]]) t := by
  have hr := D.room
  have hl := hx.length_eq.trans List.length_range
  have hn := List.mem_range.mp (hx.mem_iff.mp (List.getElem_mem hi))
  let a := D.a+D.n+D.n+ys.length
  let u := write m a xs[j]
  have hw := (h.base.out (I := I) h.count).save (h.base.index hj h.input hi) (hn.le.trans D.size)
  have he : u 101 = ys.length := (write_ne (by unfold a; omega) _ _).trans h.count
  have hb : Base D s u := h.base.write _ (Or.inr (by unfold a;omega))
  have hg := bump (I := I) he (hc.trans_le D.size)
  unfold VectorSort.emit
  refine ⟨_,hw.seq hg,?_,hb.write _ (Or.inl (by decide)),?_,?_,?_,?_⟩
  · rw [write_ne (by decide)]
    exact (write_ne (by unfold a; omega) _ _).trans hj
  · rw [write_ne (by decide)]
    exact (write_ne (by unfold a; omega) _ _).trans h.stage
  · exact (h.input.write a _ (by unfold a; omega)).write _ _ (by omega)
  · rw [write_eq]; simp
  · exact (h.done.push _).write _ _ (by omega)

def part (D : Params B) (p b : ℕ) (xs ys : List ℕ) (j : ℕ) :=
  ys ++ (xs.take j).filter (testBit D.key p b)

theorem part_limit (j : ℕ) :
    (part D p b xs ys j).length ≤ (ys++xs.filter (testBit D.key p b)).length := by
  rw [part,List.length_append,List.length_append]
  exact Nat.add_le_add_left ((List.take_sublist j xs).filter _).length_le _

def Visiting (D : Params B) (s : Mem) (p b : ℕ) (xs ys : List ℕ) (j : ℕ) (m : Mem) :=
  m 100 = j ∧ Collected D s p xs (part D p b xs ys j) m

theorem visiting_next (I : Words) (hp : p < D.U.size) (hx : xs.Perm (List.range D.n))
    (hl : (ys++xs.filter (testBit D.key p b)).length ≤ D.n)
    (fb : Fit (.lit b)) (hj : j < D.n) (h : Visiting D s p b xs ys j m) :
    ∃ t, Runs B I (choose b) m t (1+(1+1)) ∧ t 100 = j ∧
      Visiting D s p b xs ys (j+1) (write t 100 (j+1)) := by
  have hi : j < xs.length := by rwa [hx.length_eq,List.length_range]
  have hn := List.mem_range.mp (hx.mem_iff.mp (List.getElem_mem hi))
  have he := (h.2.base.current (I := I) h.2.stage hp h.1 h.2.input hi hn).equal (lit b)
    (by decide) fb
  have hs : part D p b xs ys (j+1) = part D p b xs ys j ++
      (if bit D.key p xs[j] = b then [xs[j]] else []) := by
    rw [part,part,List.take_succ_eq_append_getElem hi,List.filter_append,List.append_assoc]
    simp [List.filter_cons,testBit]
  unfold choose
  by_cases hk : bit D.key p xs[j] = b
  · rw [ite_eq_left hk] at hs
    have hu := (part_limit (D := D) (p := p) (b := b) (xs := xs) (ys := ys) (j+1)).trans hl
    rw [hs,List.length_append,List.length_singleton] at hu
    obtain ⟨t,ht,hi',hv⟩ := h.2.emit I h.1 hi hx hu
    refine ⟨t,he.use (d := .skip) hk ht,hi',write_eq ..,?_⟩
    rw [hs]
    exact hv.cursor _
  · rw [ite_eq_right hk,List.append_nil] at hs
    refine ⟨m,he.miss (c := emit) hk ((Runs.skip _ _ _).weaken (by decide : 0 ≤ (1+1))),h.1,
      write_eq ..,?_⟩
    rw [hs]
    exact h.2.cursor _

theorem collect_spec (I : Words) (h : Collected D s p xs ys m) (hp : p < D.U.size)
    (hx : xs.Perm (List.range D.n)) (b : ℕ)
    (hl : (ys++xs.filter (testBit D.key p b)).length ≤ D.n) (fb : Fit (.lit b) := by decide) :
    ∃ t, Runs B I (collect b) m t (collectCost D.n) ∧
      Collected D s p xs (ys++xs.filter (testBit D.key p b)) t := by
  have hi : Visiting D s p b xs ys 0 (write m 100 0) := by
    refine ⟨write_eq ..,?_⟩
    simpa [part] using h.cursor 0
  obtain ⟨t,ht,hu⟩ := scanning (i := 100) (b := reg 97) (Visiting D s p b xs ys)
    (fun _ _ _ h => ⟨h.1,register h.2.base.count⟩) D.size
    (fun _ hj _ h => visiting_next I hp hx hl fb hj h) hi
  refine ⟨t,ht,?_⟩
  have hh := hu.2
  rw [part,List.take_of_length_le (hx.length_eq.trans List.length_range).le] at hh
  exact hh

end DSA.RAM.Exact.VectorSort
