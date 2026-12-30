/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridTime

@[expose] public section

/-!
## Counting vacancies after scaling one snapshot

Dividing addresses by a and rounding down preserves the order of
disjoint intervals. We count a snapshot only when its live heights
are multiples of a. No condition is needed at other times.
-/

namespace DSA.Hardness.Grid.WallGeometry
open Finset
variable {J : Type} {T : Prefix J} {y : J → ℕ} {a D K t H : ℕ}

theorem scale_order (ha : 0 < a) {x b z : ℕ} (h : x+b ≤ z) :
    x/a + b/a ≤ z/a := by
  rw [Nat.le_div_iff_mul_le ha,add_mul]
  exact (Nat.add_le_add (Nat.div_mul_le_self x _) (Nat.div_mul_le_self b _)).trans h

theorem scale_top (ha : 0 < a) (hp : T.Packed y (K*a+D)) (i : J) :
    y i/a + T.height i/a ≤ K + D/a := by
  have h := scale_order ha (hp.top_nat i)
  rwa [Nat.mul_comm K, Nat.mul_add_div ha] at h

theorem scale_apart (ha : 0 < a) (hp : T.Packed y H) {i j : J} (hi : T.Active i t)
    (hj : T.Active j t) (hne : i ≠ j) :
    Spacing.Separate (y i/a) (T.height i/a) (y j/a) (T.height j/a) :=
  (hp.apart hi hj hne).imp (scale_order ha) (scale_order ha)

variable [Fintype J]

def busy (T : Prefix J) (y : J → ℕ) (a t : ℕ) :=
  (T.input.live t).biUnion fun i => Ico (y i/a) (y i/a + T.height i/a)

theorem mem_busy {p : ℕ} :
    p ∈ busy T y a t ↔ ∃ i, T.Active i t ∧ y i/a ≤ p ∧ p < y i/a + T.height i/a := by
  simp only [busy,mem_biUnion,Instance.mem_live,Prefix.active_iff,mem_Ico]

def holes (T : Prefix J) (y : J → ℕ) (a H t : ℕ) := range H \ busy T y a t

theorem holes_card (ha : 0 < a) (hp : T.Packed y (K*a+D))
    (full : T.input.load t = ((K*a : ℕ) : ℚ))
    (integral : ∀ i, T.Active i t → a ∣ T.height i) :
    (holes T y a (K+D/a) t).card = D/a := by
  have sub : busy T y a t ⊆ range (K+D/a) := by
    intro x hx
    obtain ⟨i,_,_,hi⟩ := mem_busy.mp hx
    exact mem_range.mpr (hi.trans_le (scale_top ha hp i))
  have dis : (↑(T.input.live t) : Set J).PairwiseDisjoint
      (fun i => Ico (y i/a) (y i/a + T.height i/a)) := by
    intro i hi j hj ne
    have ai := (T.active_iff i t).mp (T.input.mem_live.mp hi)
    have aj := (T.active_iff j t).mp (T.input.mem_live.mp hj)
    apply disjoint_left.mpr
    intro x hxi hxj
    have := mem_Ico.mp hxi
    have := mem_Ico.mp hxj
    rcases scale_apart ha hp ai aj ne with h|h <;> omega
  have size : (busy T y a t).card = K := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [busy,card_biUnion dis,Finset.sum_mul]
    rw [T.load_nat,Nat.cast_inj] at full
    refine Eq.trans ?_ full
    refine sum_congr rfl fun i hi => ?_
    have act := (T.active_iff i t).mp (T.input.mem_live.mp hi)
    rw [Nat.card_Ico,Nat.add_sub_cancel_left,Nat.div_mul_cancel (integral i act)]
  rw [holes,card_sdiff_of_subset sub,card_range,size,Nat.add_sub_cancel_left]

end DSA.Hardness.Grid.WallGeometry
