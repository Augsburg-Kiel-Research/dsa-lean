/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveDraw

/-!
# Local estimates from shared draws

A test sums weighted contributions. Each contribution reads one draw
group of its row. Different contributions and different tests can read
the same draw, even with different thresholds. The only required size
bound is on the total weight in one row for one test.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K I V G E J A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [Nonempty V] [Fintype G] [DecidableEq G]

namespace Fixing

/-- A single coordinate of the product distribution is uniform. -/
theorem coordinate_mean (g : G) (f : V → K) :
    mean (fun y : G → V => f (y g)) = mean f := by
  let k := fun p : V × (G → V) => f (p.2 g)
  have he := (exchange g).sum_comp k
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  have h : (∑ v, ∑ _ : G → V, f v) = ∑ _ : V, ∑ y : G → V, f (y g) := by
    simpa only [k, exchange, Equiv.coe_fn_mk, Function.update_self] using he
  have h₁ : (0 : K) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h₂ : (0 : K) < Fintype.card (G → V) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_comm, sum_const, sum_const, card_univ, card_univ,
    nsmul_eq_mul, nsmul_eq_mul] at h
  rw [mean, mean, div_eq_div_iff h₂.ne' h₁.ne']
  exact (mul_comm _ _).trans (h.symm.trans (mul_comm _ _))

/-- The nonnegative weight and the indicator are separate. A test can
reuse one group arbitrarily many times. -/
structure Piece (G V K : Type*) where
  group : G
  weight : K
  accept : V → Bool
  upper : K

namespace Piece

def value (p : Piece G V K) (y : G → V) : K :=
  p.weight * (if p.accept (y p.group) then 1 else 0)

def Valid (p : Piece G V K) : Prop :=
  0 ≤ p.weight ∧ mean (fun v => if p.accept v then (1 : K) else 0) ≤ p.upper

omit [Fintype G] [DecidableEq G] [Nonempty V] [IsStrictOrderedRing K] in
theorem Valid.bounds {p : Piece G V K} (h : p.Valid) (y : G → V) :
    0 ≤ p.value y ∧ p.value y ≤ p.weight := by
  unfold value
  split <;> simp [h.1]

theorem Valid.expectation {p : Piece G V K} (h : p.Valid) :
    mean p.value ≤ p.weight * p.upper := by
  let f := fun v => if p.accept v then (1 : K) else 0
  have eq : mean p.value = p.weight * mean f := by
    rw [← coordinate_mean p.group f, mean, mean]
    unfold value
    rw [← mul_sum, mul_div_assoc]
  rw [eq]
  exact mul_le_mul_of_nonneg_left h.2 h.1

end Piece

variable [Fintype I] [DecidableEq I] [Fintype E] [Fintype J] [Fintype A]

structure Collection (G V I E J A K : Type*) [Fintype A] [Fintype V]
    [Field K] [LinearOrder K] where
  groups : E → Finset G
  terms : E → J → I → A → Piece G V K
  valid : ∀ e j i a, (terms e j i a).Valid
  local_group : ∀ e j i a, (terms e j i a).group ∈ groups e
  mass_le : ∀ e j i, (∑ a, (terms e j i a).weight) ≤ 1

namespace Collection

variable (C : Collection G V I E J A K)

def row : Rows K I V G E J where
  scope := C.groups
  value e j i y := ∑ a, (C.terms e j i a).value y
  range e j i y := by
    exact ⟨sum_nonneg fun a _ => ((C.valid e j i a).bounds y).1,
      (sum_le_sum fun a _ => ((C.valid e j i a).bounds y).2).trans (C.mass_le e j i)⟩
  local_value e j i x y h := by
    apply sum_congr rfl
    intro a _
    unfold Piece.value
    rw [h _ (C.local_group e j i a)]

omit [DecidableEq I] [Fintype I] [Fintype E] [Fintype J] in
theorem row_upper (e : E) (j : J) (i : I) :
    mean (C.row.value e j i) ≤
      ∑ a, (C.terms e j i a).weight * (C.terms e j i a).upper := by
  apply le_trans _ (sum_le_sum (s := univ) (fun a _ => (C.valid e j i a).expectation))
  simp only [mean, row, div_eq_mul_inv]
  rw [sum_comm, sum_mul]

/-- Input weights are expressed in units of one row width. Dividing by
the number of rows yields a deviation of at most ξ in strip units. -/
theorem estimates {S : ℕ} (hS : 8 ≤ S) (hrows : Fintype.card I = S^400)
    (hdeg : ∀ e, (C.groups e).card ≤ S^10)
    (hdep : ∀ g, (univ.filter fun e => g ∈ C.groups e).card ≤ S^10)
    (htests : Fintype.card J ≤ S^(2000*S)) :
    ∃ y : G → I → V, ∀ e j,
      (∑ i, ∑ a, (C.terms e j i a).value (fun g => y g i)) / (Fintype.card I : K) ≤
        (∑ i, ∑ a, (C.terms e j i a).weight * (C.terms e j i a).upper) /
          (Fintype.card I : K) + 1 / (S : K)^120 := by
  obtain ⟨y,hy⟩ := C.row.simultaneous hS hrows hdeg hdep htests
  refine ⟨y,fun e j => ?_⟩
  have h := (abs_lt.mp (hy e j)).2
  have h₁ := sum_le_sum (s := univ) (fun i _ => C.row_upper e j i)
  have hn : (0 : K) < Fintype.card I := Nat.cast_pos.mpr (by rw [hrows]; positivity)
  rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  simp only [row] at h h₁
  linarith

end Collection
end Fixing

namespace Draw

open Fixing

variable {D : ℕ}

/-- A contribution to the test for an old index, or a forbidden band. -/
def single (g : G) (w : K) (u j : Fin D) : Piece G (Fin (samples D)) K where
  group := g
  weight := w
  accept z := decide (draw z u = j)
  upper := rate u

omit [Fintype G] [DecidableEq G] in
theorem single_valid (g : G) {w : K} (hw : 0 ≤ w) (u j : Fin D) :
    (single g w u j).Valid := by
  refine ⟨hw,?_⟩
  simpa [single] using point_le (K := K) u j

/-- A contribution to the virtual survival test, also used with q = v
for the actual surviving width. -/
def tail (g : G) (w : K) (u q : Fin D) : Piece G (Fin (samples D)) K where
  group := g
  weight := w
  accept z := decide (q ≤ draw z u)
  upper := weight q / weight u

omit [Fintype G] [DecidableEq G] in
theorem tail_valid (g : G) {w : K} (hw : 0 ≤ w) {u q : Fin D} (hu : u ≤ q) :
    (tail g w u q).Valid := by
  refine ⟨hw,?_⟩
  simpa [tail] using (tail_mean (K := K) hu).le

end Draw

end DSA.Reserve
