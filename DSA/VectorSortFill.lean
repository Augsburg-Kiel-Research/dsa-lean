/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.VectorSortState

@[expose] public section

/-!
# Initializing and copying the permutation vector

One common scan either writes the identity permutation or
copies from the scratch array. Its invariant retains the
contents of the latter and the current bit position.
-/

namespace DSA.RAM.Exact.VectorSort
open Block Term
open scoped DSA.RAM.Block

variable {B : ℕ} {D : Params B} {m s t : Mem} {p i j b : ℕ}
    {xs ys : List ℕ} {I : Words}

structure Fill (D : Params B) (s : Mem) (p : ℕ) (xs ys : List ℕ) (j : ℕ) (m : Mem) : Prop where
  base : Base D s m
  stage : m 99 = p
  input : Arr m (D.a+D.n+D.n) xs
  cursor : m 100 = j
  done : Arr m (D.a+D.n) (ys.take j)

def put (v : E) := set atResult v
def fill (v : E) := scan 100 (reg 97) (put v)
def fillCost (n : ℕ) := 1+(n*(1+1+1)+1)

theorem Fill.next (h : Fill D s p xs ys j m) (hj : j < D.n) (hl : ys.length = D.n)
    (hy : ∀ i ∈ ys, i < D.n) {v : E}
    (hv : Term B I m v (ys[j]'(by omega))) (fv : Fit v) :
    ∃ t, Runs B I (put v) m t 1 ∧ t 100 = j ∧
      Fill D s p xs ys (j+1) (write t 100 (j+1)) := by
  have ha := D.room
  have hn : j < ys.length := by omega
  let x := ys[j]
  let a := D.a+D.n+j
  let t := write m a x
  have hx : x ≤ B := (hy x (List.getElem_mem _)).le.trans D.size
  have ht := ((h.base.result (I := I)).add (register h.cursor)).save hv hx (by decide) fv
  have hc : Base D s t := h.base.write x (Or.inr (by unfold a; omega))
  have hd : Arr t (D.a+D.n) (ys.take (j+1)) := by
    have hh := h.done.push x
    rw [List.length_take,min_eq_left hn.le] at hh
    rw [List.take_succ_eq_append_getElem hn]
    exact hh
  refine ⟨t,ht,(write_ne (by unfold a; omega) _ _).trans h.cursor,
    hc.write _ (Or.inl (by decide)),?_,?_,write_eq ..,hd.write _ _ (by omega)⟩
  · rw [write_ne (by decide)]
    exact (write_ne (by unfold a; omega) _ _).trans h.stage
  · exact (h.input.write a x (by unfold a; omega)).write _ _ (by omega)

theorem fill_spec (h : Base D s m) (hs : m 99 = p) (ha : Arr m (D.a+D.n+D.n) xs)
    (hl : ys.length = D.n) (hy : ∀ i ∈ ys, i < D.n) (v : E)
    (hv : ∀ j (hj : j < D.n) t, Fill D s p xs ys j t → Term B I t v (ys[j]'(by omega)))
    (fv : Fit v := by decide) :
    ∃ t, Runs B I (fill v) m t (fillCost D.n) ∧ Base D s t ∧ t 99 = p ∧ Arr t (D.a+D.n) ys := by
  have hr := D.room
  have hi : Fill D s p xs ys 0 (write m 100 0) :=
    ⟨h.write _ (Or.inl (by decide)),(write_ne (by decide) _ _).trans hs,
      ha.write _ _ (by omega),write_eq ..,by simp [Arr]⟩
  obtain ⟨t,ht,hu⟩ := scanning (i := 100) (b := reg 97) (Fill D s p xs ys)
    (fun _ _ _ h => ⟨h.cursor,register h.base.count⟩) D.size
    (fun j hj t h => h.next hj hl hy (hv j hj t h) fv) hi
  refine ⟨t,ht,hu.base,hu.stage,?_⟩
  simpa only [List.take_of_length_le hl.le] using hu.done

def start := zero 99 ▷ fill (reg 100)
def copy := fill (.get atExtra)

theorem start_spec (I : Words) (h : Base D s m) :
    ∃ t, Runs B I start m t (1+fillCost D.n) ∧ Base D s t ∧ t 99 = 0 ∧
      Arr t (D.a+D.n) (List.range D.n) := by
  have hv := (lit (B := B) (I := I) (m := m) 0).assign 99 (Nat.zero_le B)
  have he : Base D s (write m 99 0) := h.write _ (Or.inl (by decide))
  obtain ⟨t,ht,hu⟩ := fill_spec (I := I) (ys := List.range D.n) (xs := []) he (write_eq ..)
    (by simp [Arr]) List.length_range (fun _ => List.mem_range.mp) (reg 100)
    (fun j _ t h => (register h.cursor).eq (by simp))
  exact ⟨t,hv.seq ht,hu⟩

theorem copy_spec (I : Words) (h : Base D s m) (hs : m 99 = p)
    (ha : Arr m (D.a+D.n+D.n) ys) (hy : ys.Perm (List.range D.n)) :
    ∃ t, Runs B I copy m t (fillCost D.n) ∧ Base D s t ∧ t 99 = p ∧ Arr t (D.a+D.n) ys :=
  fill_spec h hs ha (hy.length_eq.trans List.length_range)
    (fun i hi => List.mem_range.mp (hy.mem_iff.mp hi)) (.get atExtra)
    (fun j _ t h => (h.base.extra.add (register h.cursor)).get (h.input j _))

end DSA.RAM.Exact.VectorSort
