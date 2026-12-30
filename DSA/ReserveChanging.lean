/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveLongGaps

/-!
# Width of changing cells near a slot

Charge each changing atom to an edge at which its indicator changes.
The indicator is constant throughout the window at every other atom.
The period of any stopping row containing the slot stays in that window.
-/

@[expose] public section

namespace DSA.Reserve.Variation.Copy

open Finset

variable {ι A : Type} [LinearOrder A] [Fintype A] {m n : ℕ} (C : Copy ι A m n)
    (j : Fin m) (coord : ℕ → ℤ) (l r : ℤ)

def changed (k : ℕ) := univ.filter fun x =>
  l ≤ coord k ∧ coord (k+1) ≤ r ∧ C.occupied j x k ≠ C.occupied j x (k+1)

def moving := (range n).biUnion (C.changed j coord l r)

theorem weight_moving {w : A → ℚ} (hw : ∀ x, 0 ≤ w x) :
    Demand.width w (C.moving j coord l r) ≤ ∑ k ∈ range n,
      if l ≤ coord k ∧ coord (k+1) ≤ r then C.variation w k else 0 := by
  apply (Demand.width_union hw _ _).trans
  apply sum_le_sum
  intro k _
  by_cases h : l ≤ coord k ∧ coord (k+1) ≤ r
  · rw [ite_eq_left h]
    apply le_trans (b := ∑ x, change (w x) (C.occupied j x k) (C.occupied j x (k+1)))
    · rw [Demand.width,changed,sum_filter]
      apply sum_le_sum
      intro x _
      by_cases he : C.occupied j x k = C.occupied j x (k+1) <;> simp [h.1,h.2,change,he]
    · apply single_le_sum _ (mem_univ j)
      intro u _
      apply sum_nonneg
      intro x _
      unfold change
      split <;> first | exact hw x | exact le_rfl
  · rw [ite_eq_right h]
    have he : C.changed j coord l r k = ∅ := by
      ext x
      simp only [changed,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      exact fun he => h ⟨he.1,he.2.1⟩
    rw [he,Demand.width,sum_empty]

theorem stationary (hc : Monotone coord) {x : A} (hx : x ∉ C.moving j coord l r)
    {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (ha' : coord a ∈ Icc l r)
    (hb' : coord b ∈ Icc l r) : C.occupied j x a = C.occupied j x b := by
  have aux (i k : ℕ) (h : i ≤ k) (hk : k ≤ n) (hl : l ≤ coord i) (hr : coord k ≤ r) :
      C.occupied j x i = C.occupied j x k := by
    induction k, h using Nat.le_induction with
    | base => rfl
    | succ k h ih =>
      apply (ih (Nat.le_of_succ_le hk) ((hc (Nat.le_succ k)).trans hr)).trans
      by_contra he
      exact hx (mem_biUnion.mpr ⟨k,mem_range.mpr hk,
        mem_filter.mpr ⟨mem_univ _,hl.trans (hc h),hr,he⟩⟩)
  rcases le_total a b with h | h
  · exact aux a b h hb (mem_Icc.mp ha').1 (mem_Icc.mp hb').2
  · exact (aux b a h ha (mem_Icc.mp hb').1 (mem_Icc.mp ha').2).symm

theorem moving_whole {x y : A} (hx : x ∈ C.moving j coord l r)
    (h : ∀ k, C.occupied j x k = C.occupied j y k) : y ∈ C.moving j coord l r := by
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨_,hl,hr,he⟩ := mem_filter.mp hx
  rw [h,h] at he
  exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,hl,hr,he⟩⟩

end DSA.Reserve.Variation.Copy

namespace DSA.Parameters.Trial

open Finset Reserve Time

theorem samePeriod_dist {D : ℕ} (hd : 1024 ≤ D) {r : RowId D} {s t : ℤ}
    (h : samePeriod r s t) :
    s ∈ Icc (t - ((4*(base D)^8 : ℕ) : ℤ)) (t + ((4*(base D)^8 : ℕ) : ℤ)) := by
  let J := (base D)^8
  let u := (serial D).symm r
  let k := (t - (u.1.val : ℤ)) / (2 * (J : ℤ))
  have hj : 0 < J := Nat.pow_pos (Address.base_pos hd)
  have hj' : 0 < 2 * (J : ℤ) := by positivity
  have h₁ := Int.emod_add_mul_ediv (t - (u.1.val : ℤ)) (2 * (J : ℤ))
  have h₂ := Int.emod_nonneg (t - (u.1.val : ℤ)) hj'.ne'
  have h₃ := Int.emod_lt_of_pos (t - (u.1.val : ℤ)) hj'
  have he : Boundary.cut u k = (u.1.val : ℤ) + 2 * (J : ℤ) * k := by
    unfold Boundary.cut
    change _ + (J : ℤ) * _ = _
    ring
  have hs : Boundary.cut u (k+1) - Boundary.cut u k = 2 * (J : ℤ) := Boundary.spacing _ _
  have hl : Boundary.cut u k ≤ t := by rw [he]; unfold k; omega
  have hr : t < Boundary.cut u (k+1) := by rw [he] at hs; unfold k at hs; unfold k; omega
  have ha : Boundary.cut u k ≤ s := (h k).mpr hl
  have hb : s < Boundary.cut u (k+1) := lt_of_not_ge (fun hn => hr.not_ge ((h _).mp hn))
  change s ∈ Icc (t - ((4*J : ℕ) : ℤ)) (t + ((4*J : ℕ) : ℤ))
  rw [mem_Icc,Nat.cast_mul,Nat.cast_ofNat]
  omega

end DSA.Parameters.Trial
