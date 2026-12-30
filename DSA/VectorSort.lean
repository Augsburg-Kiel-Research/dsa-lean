/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.VectorSortFill
public import DSA.VectorSortPass

@[expose] public section

/-!
# A stable vector sort in the exact RAM language

The subroutine takes a vector in memory and returns its stable
permutation. The running time includes every load, store and branch.
No initialization of the result or scratch array is required.
-/

namespace DSA.RAM.Exact.VectorSort
open Block Term
open scoped DSA.RAM.Block

variable {B : ℕ} {D : Params B} {m s t : Mem} {p i j b : ℕ}
    {xs ys : List ℕ} {I : Words}

def pass := zero 101 ▷ collect 0 ▷ collect 1 ▷ copy

def passCost (n : ℕ) := 1 + (collectCost n + (collectCost n + fillCost n))

def sort := start ▷ scan 99 (.size (reg 98)) pass

def cost (n U : ℕ) := (1+fillCost n) + (1+(U.size*(passCost n+1+1)+1))

structure Stage (D : Params B) (s : Mem) (p : ℕ) (m : Mem) : Prop where
  base : Base D s m
  stage : m 99 = p
  order : Arr m (D.a+D.n) (indices D.key D.n p)

theorem start_collect (h : Stage D s p m) :
    Collected D s p (indices D.key D.n p) [] (write m 101 0) := by
  have := D.room
  exact ⟨h.base.write _ (Or.inl (by decide)),(write_ne (by decide) _ _).trans h.stage,
    h.order.write _ _ (by omega),write_eq ..,by simp [Arr]⟩

theorem pass_spec (I : Words) (h : Stage D s p m) (hp : p < D.U.size) :
    ∃ t, Runs B I pass m t (passCost D.n) ∧ t 99 = p ∧ Stage D s (p+1) (write t 99 (p+1)) := by
  have hr := D.room
  let xs := indices D.key D.n p
  have hx : xs.Perm (List.range D.n) := perm _ _ _
  have hs : (shuffle D.key p xs).Perm (List.range D.n) :=
    (shuffle_perm _ _ _).trans hx
  have hl := hs.length_eq.trans List.length_range
  have h₀ : ([] ++ xs.filter (testBit D.key p 0)).length ≤ D.n := by
    rw [List.nil_append]
    exact (List.length_filter_le _ _).trans (hx.length_eq.trans List.length_range).le
  have hz := (lit (B := B) (I := I) (m := m) 0).assign 101 (Nat.zero_le B)
  obtain ⟨u,hu,hu'⟩ := collect_spec I (start_collect h) hp hx 0 h₀
  obtain ⟨v,hv,hv'⟩ := collect_spec I hu' hp hx 1 hl.le
  obtain ⟨t,ht,hb,he,ha⟩ := copy_spec I hv'.base hv'.stage hv'.done hs
  have hh := hz.seq (hu.seq (hv.seq ht))
  refine ⟨t,hh,he,hb.write _ (Or.inl (by decide)),write_eq ..,?_⟩
  rw [indices]
  exact ha.write _ _ (by omega)

theorem run (I : Words) (h : Base D s m) :
    ∃ t, Runs B I sort m t (cost D.n D.U) ∧ Stage D s D.U.size t := by
  have hr := D.room
  obtain ⟨u,hu,hb,_,ha⟩ := start_spec I h
  have hi : Stage D s 0 (write u 99 0) := ⟨hb.write _ (Or.inl (by decide)),write_eq ..,
    ha.write _ _ (by omega)⟩
  have hl : D.U.size ≤ B := (Nat.size_le.mpr Nat.lt_two_pow_self).trans D.cap
  obtain ⟨t,ht,hf⟩ := scanning (i := 99) (b := .size (reg 98)) (Stage D s)
    (fun _ _ _ h => ⟨h.stage,(register h.base.upper).size⟩) hl
    (fun _ hp _ h => pass_spec I h hp) hi
  exact ⟨t,hu.seq ht,hf⟩

theorem cost_bound (n U : ℕ) : cost n U ≤ 16*(n+1)*(U.size+1) := by
  simp only [cost,passCost,collectCost,fillCost,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  rw [Nat.mul_assoc 16 n,Nat.mul_comm n U.size]
  omega

variable {a n U : ℕ} {key : ℕ → ℕ}

/-- Stable order in a self-contained slice of memory. -/
theorem stable_spec (I : Words) (hn : n ≤ B) (hu : U ≤ B) (ha : m 96 = a)
    (hc : m 97 = n) (he : m 98 = U) (hr : 102 ≤ a)
    (hx : ∀ i < n, m (a+i) = key i) (hk : ∀ i < n, key i ≤ U) :
    ∃ t, Runs B I sort m t (cost n U) ∧ Arr t (a+n) (indices key n U.size) ∧
      (∀ j, (j < 99 ∨ 102 ≤ j) → (j < a+n ∨ a+3*n ≤ j) → t j = m j) := by
  let D : Params B := ⟨a,n,U,key,hr,hn,hu,hk⟩
  have hb : Base D m m := ⟨ha,hc,he,hx,fun _ _ _ => rfl⟩
  obtain ⟨t,ht,hf⟩ := run I hb
  exact ⟨t,ht,hf.order,hf.base.safe⟩

/-- Sorted permutation, exact cost in ticks, and memory preservation. -/
theorem spec (I : Words) (hn : n ≤ B) (hu : U ≤ B) (ha : m 96 = a)
    (hc : m 97 = n) (he : m 98 = U) (hr : 102 ≤ a)
    (hx : ∀ i < n, m (a+i) = key i) (hk : ∀ i < n, key i ≤ U) :
    ∃ t : Mem, ∃ xs : List ℕ, Runs B I sort m t (cost n U) ∧ xs.Perm (List.range n) ∧
      xs.Pairwise (fun i j => key i ≤ key j) ∧
      (∀ i (hi : i < xs.length), t (a+n+i) = xs[i]) ∧
      (∀ j, (j < 99 ∨ 102 ≤ j) → (j < a+n ∨ a+3*n ≤ j) → t j = m j) := by
  obtain ⟨t,ht,ho,hp⟩ := stable_spec I hn hu ha hc he hr hx hk
  exact ⟨t,_,ht,perm _ _ _,sorted hk,ho,hp⟩

end DSA.RAM.Exact.VectorSort
