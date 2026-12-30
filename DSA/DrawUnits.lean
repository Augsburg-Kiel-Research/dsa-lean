/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Comparison

@[expose] public section

/-!
# Grouping tests by the actual coordinate units

Label the draw of a period by the coordinate of its first slot.
Both the number of labels used at a unit and the number of units
using any one label are at most 4J+1. The bound is independent of
the number of slots in the copy.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {r : RowId D} {s t : ℚ} {d : ℕ}
    {V : Node ι} {u v : ℤ}

def radiusUnits (D : ℕ) : ℤ := 2 * ((base D : ℤ)^8)

set_option exponentiation.threshold 512

theorem samePeriod.le (h : samePeriod r u v) : u ≤ v + radiusUnits D := by
  let i := (serial D).symm r
  let k := (u - i.1.val) / radiusUnits D
  have hp : 0 < radiusUnits D := by
    have hc := i.1.isLt
    have hh : 0 < (base D : ℕ)^8 := by omega
    unfold radiusUnits
    rw [← Nat.cast_pow]
    positivity
  have eq (b : ℤ) : Boundary.cut i b = (i.1.val : ℤ) + radiusUnits D * b := by
    unfold Boundary.cut radiusUnits
    push_cast
    ring
  have h₁ : Boundary.cut i k ≤ u := by
    rw [eq]
    have hm := Int.emod_nonneg (u-i.1.val) hp.ne'
    have he := Int.emod_add_mul_ediv (u-i.1.val) (radiusUnits D)
    change (u-↑i.1.val) % radiusUnits D + radiusUnits D * k = _ at he
    linarith
  have h₂ : u < Boundary.cut i (k+1) := by
    rw [eq]
    have hm := Int.emod_lt_of_pos (u-i.1.val) hp
    have he := Int.emod_add_mul_ediv (u-i.1.val) (radiusUnits D)
    change (u-↑i.1.val) % radiusUnits D + radiusUnits D * k = _ at he
    linarith
  have h₃ : Boundary.cut i k ≤ v := (h k).mp h₁
  rw [eq] at h₂ h₃
  linarith

theorem samePeriod.close (h : samePeriod r u v) :
    u - radiusUnits D ≤ v ∧ v ≤ u + radiusUnits D :=
  ⟨sub_le_iff_le_add.mpr h.le,samePeriod.le fun k => (h k).symm⟩

noncomputable def units (T : Trial X D H) (d : ℕ) (V : Node ι) :=
  V.times.image (T.position d)

def scopeOf (D : ℕ) {U : Finset ℤ} (e : ↥U) :=
  univ.filter fun g : ↥U => e.val - radiusUnits D ≤ g.val ∧ g.val ≤ e.val + radiusUnits D

theorem scope_size (hd : 1024 ≤ D) {U : Finset ℤ} (e : ↥U) :
    (scopeOf D e).card ≤ (base D)^10 := by
  have hc : (scopeOf D e).card ≤ (Icc (e.val-radiusUnits D) (e.val+radiusUnits D)).card := by
    refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    exact fun _ h => mem_Icc.mpr (mem_filter.mp h).2
  have hs := base_large hd
  have hp : 0 < (base D)^8 := Nat.pow_pos (base_pos hd)
  have he : 5 ≤ (base D)^2 := (by decide : 5 ≤ 3^2).trans (Nat.pow_le_pow_left (by omega) _)
  rw [Int.card_Icc,radiusUnits,← Nat.cast_pow] at hc
  change _ ≤ (base D)^(2+8)
  rw [pow_add]
  exact le_trans (by omega : _ ≤ 5 * (base D)^8) (Nat.mul_le_mul_right _ he)

theorem scope_dep (hd : 1024 ≤ D) {U : Finset ℤ} (g : ↥U) :
    (univ.filter fun e => g ∈ scopeOf D e).card ≤ (base D)^10 := by
  refine le_trans (card_le_card ?_) (scope_size hd g)
  intro e he
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp (mem_filter.mp he).2).2
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

noncomputable def unitPeriod (T : Trial X D H) (d : ℕ) (V : Node ι)
    (u : ℤ) (r : RowId D) : Finset ℚ := by
  classical
  exact V.times.filter fun t => samePeriod r (T.position d t) u

theorem unitPeriod_eq (hv : V ∈ T.copies d) (ht : t ∈ V.times) :
    T.unitPeriod d V (T.position d t) r = T.period d t r := by
  unfold unitPeriod period
  rw [copyAt_eq hv ht]

theorem unitPeriod_exists (e : ↥(T.units d V)) (r : RowId D) :
    (T.unitPeriod d V e.val r).Nonempty := by
  classical
  obtain ⟨t,ht,he⟩ := mem_image.mp e.property
  exact ⟨t,mem_filter.mpr ⟨ht,by rw [he]; exact fun _ => Iff.rfl⟩⟩

noncomputable def key (T : Trial X D H) (d : ℕ) (_V : Node ι)
    (P : Finset ℚ) : ℤ :=
  if h : P.Nonempty then T.position d (P.min' h) else 0

theorem key_close (e : ↥(T.units d V)) (r : RowId D) :
    let k := T.key d V (T.unitPeriod d V e.val r)
    k ∈ T.units d V ∧ e.val - radiusUnits D ≤ k ∧ k ≤ e.val + radiusUnits D := by
  classical
  have hn := unitPeriod_exists e r
  simp only [key,dite_eq_left hn]
  obtain ⟨ht,he⟩ := mem_filter.mp (min'_mem _ hn)
  exact ⟨mem_image_of_mem _ ht,by have := he.close; omega⟩

end DSA.Parameters.Trial
