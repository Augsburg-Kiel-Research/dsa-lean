/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinTucker

@[expose] public section

/-!
# Alternating subsequences of signed faces

A signed face prescribes some entries of a binary sequence. Its longest
alternating subsequence is a lower bound on the number of constant
runs of every completion. The first sign of an optimal subsequence
is forced, even when the subsequence itself is not unique.
-/

namespace DSA.Join.Tucker
open Finset
open scoped Classical

inductive Zig (S : Face) : Vertex → ℕ → Prop
  | one {x} (hx : x ∈ S) : Zig S x 1
  | more {x y k} (hx : x ∈ S) (hy : Zig S y k) (lt : x.1 < y.1) (ne : x.2 ≠ y.2) : Zig S x (k+1)

variable {S T : Face} {x : Vertex} {k n : ℕ}

theorem Zig.mem (h : Zig S x k) : x ∈ S := by cases h <;> assumption

theorem Zig.reverse (h : Zig S x k) : Zig (rev S) (opp x) k := by
  induction h with
  | one hx => exact .one (mem_image_of_mem _ hx)
  | more hx _ hl hn ih => exact .more (mem_image_of_mem _ hx) ih hl (by simpa [opp] using hn)

theorem Zig.mono (h : Zig S x k) (ht : S ⊆ T) : Zig T x k := by
  induction h with
  | one hx => exact .one (ht hx)
  | more hx _ hl hn ih => exact .more (ht hx) ih hl hn

theorem Zig.bound (h : Zig S x k) (hw : Within S n) : x.1+k ≤ n := by
  induction h with
  | one hx => exact hw _ hx
  | more hx _ hl hn ih => omega

noncomputable def longest (n : ℕ) (S : Face) :=
  Nat.findGreatest (fun j => ∃ x, Zig S x j) n

theorem Zig.length (h : Zig S x k) (hw : Within S n) : k ≤ longest n S :=
  Nat.le_findGreatest (P := fun j => ∃ x, Zig S x j) (by have := h.bound hw; omega) ⟨x,h⟩

theorem witness (h : Legal n S) : ∃ x, Zig S x (longest n S) := by
  obtain ⟨x,hx⟩ := h.live
  exact Nat.findGreatest_spec (P := fun j => ∃ x, Zig S x j)
    (show 1 ≤ n by have := h.within _ hx; omega) ⟨x,Zig.one hx⟩

theorem length_pos (h : Legal n S) : 1 ≤ longest n S :=
  (Zig.one (first h.live).1).length h.within

theorem length_reverse (h : Legal n S) : longest n (rev S) = longest n S := by
  obtain ⟨_,hx⟩ := witness h
  obtain ⟨_,hy⟩ := witness h.reverse
  have he := hy.reverse
  rw [rev_rev] at he
  exact le_antisymm (he.length h.within) (hx.reverse.length h.reverse.within)

theorem initial (h : Legal n S) (hx : Zig S x (longest n S)) : (head S).2 = x.2 := by
  by_contra hn
  have hh := first h.live
  have hl := lt_of_le_of_ne (hh.2 _ hx.mem) (fun he => hn (congrArg Prod.snd
    (h.valid.same hh.1 hx.mem he)))
  exact (Nat.not_succ_le_self _) ((Zig.more hh.1 hx hl hn).length h.within)

theorem initial_mono (h : Legal n S) (h' : Legal n T) (ht : S ⊆ T)
    (he : longest n S = longest n T) : (head S).2 = (head T).2 := by
  obtain ⟨_,hx⟩ := witness h
  have hy := hx.mono ht
  rw [he] at hy
  exact (initial h hx).trans (initial h' hy).symm

def extendsBits (S : Face) (b : ℕ → Bool) : Prop := ∀ x ∈ S, b x.1 = x.2

def runs (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i+2 => runs b (i+1) + if b i = b (i+1) then 0 else 1

theorem runs_mono (b : ℕ → Bool) : Monotone (runs b) := by
  apply monotone_nat_of_le_succ
  rintro (_|i)
  · simp [runs]
  · rw [show runs b (i+2) = runs b (i+1) + if b i = b (i+1) then 0 else 1 from rfl]
    exact Nat.le_add_right _ _

theorem runs_inc (b : ℕ → Bool) {i j : ℕ} (h : i < j) (hne : b i ≠ b j) :
    runs b (i+1) < runs b (j+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [show runs b (j+2) = runs b (j+1) + if b j = b (j+1) then 0 else 1 from rfl]
    by_cases he : b j = b (j+1)
    · rw [ite_eq_left he,add_zero]
      exact ih (lt_of_le_of_ne (Nat.le_of_lt_succ h) (by rintro rfl; exact hne he))
        (by rwa [he])
    · rw [ite_eq_right he]
      exact Nat.lt_succ_of_le (runs_mono b h)

theorem Zig.completed {b : ℕ → Bool} (h : Zig S x k) (hw : Within S n) (hb : extendsBits S b) :
    runs b (x.1+1) + k ≤ runs b n + 1 := by
  induction h with
  | one hx => exact Nat.add_le_add_right (runs_mono b (hw _ hx)) _
  | more hx hy hl hn ih =>
    have hv := runs_inc b hl (by rwa [hb _ hx,hb _ hy.mem])
    omega

theorem runs_bound (h : Legal n S) {b : ℕ → Bool} (hb : extendsBits S b) :
    longest n S ≤ runs b n := by
  obtain ⟨x,hx⟩ := witness h
  have he := hx.completed h.within hb
  have hp : 1 ≤ runs b (x.1+1) := runs_mono b (show 1 ≤ x.1+1 by omega)
  omega

end DSA.Join.Tucker
