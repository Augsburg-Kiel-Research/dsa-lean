/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeTable

@[expose] public section

/-!
# Consecutive unselected ranks

Every full block contributes a cut. Unselected consecutive ranks share
their last cut, and each unselected rank is within two blocks of it.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {s : ℕ}

structure Plan (T : Table s) where
  f : Block s → Pick
  good : T.schedule.Invariant T.blocks f

namespace Plan
open Table
variable {T : Table s} (P : Plan T)

def cuts (i : Fin s) :=
  (T.blocks.filter fun j => j.1 = i).image fun j => selected j (P.f j)

def before (i : Fin s) (n : ℕ) := ((P.cuts i).filter fun k => k ≤ n).sup id

theorem before_le (i : Fin s) (n : ℕ) : P.before i n ≤ n :=
  Finset.sup_le fun _ h => (mem_filter.mp h).2

theorem next (i : Fin s) (n : ℕ) (h : n+1 ∉ P.cuts i) :
    P.before i n = P.before i (n+1) := by
  unfold before
  congr 1
  apply filter_congr
  intro k hk
  have : k ≠ n+1 := fun e => h (e ▸ hk)
  omega

theorem near (i : Fin s) (n : ℕ) (hn : n ≤ T.top i) :
    n < P.before i n + 2*len s := by
  have hp : 0 < len s := Nat.mul_pos (by decide) T.pos
  have hd := Nat.div_add_mod n (len s)
  have hm := Nat.mod_lt n hp
  cases he : n / len s with
  | zero =>
    rw [he,mul_zero] at hd
    omega
  | succ z =>
    rw [he,mul_comm (len s)] at hd
    let j : Block s := (i,z)
    have hj : j ∈ T.blocks := (T.mem_blocks _).mpr (by
      change (z+1)*len s ≤ T.top i
      omega)
    have hk : (P.f j).1 ∈ range (8*s) := P.good.1 j hj
    have hc : selected j (P.f j) ∈ P.cuts i :=
      mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,rfl⟩,rfl⟩
    obtain ⟨hl,hu⟩ := full_bounds j _ hk
    obtain ⟨hl',hu'⟩ := selected_bounds j (P.f j)
    change z * len s + 1 ≤ _ at hl
    change _ ≤ (z+1) * len s at hu
    have hle : selected j (P.f j) ≤ n := by omega
    have he' : selected j (P.f j) ≤ P.before i n :=
      le_sup (f := id) (mem_filter.mpr ⟨hc,hle⟩)
    rw [Nat.succ_mul] at hd
    omega

def selectedAt (t : ℚ) := univ.filter fun i => T.rank i t ∈ P.cuts i

theorem covered (t : ℚ) (ht : t ∈ T.times) :
    P.selectedAt t ⊆ (T.schedule.seen T.blocks P.f t).image Prod.fst := by
  intro i hi
  obtain ⟨j,hj,hk⟩ := mem_image.mp (mem_filter.mp hi).2
  obtain ⟨hmem,he⟩ := mem_filter.mp hj
  subst i
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hmem,mem_filter.mpr ⟨ht,hk.le,hk.ge⟩⟩,rfl⟩

theorem load (t : ℚ) (ht : t ∈ T.times) {d : ℕ} (hw : T.schedule.words.card ≤ 2^d) :
    (P.selectedAt t).card ≤ d := by
  apply (card_le_card (P.covered _ ht)).trans
  apply card_image_le.trans
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Blocks.simultaneous T.valid P.good ht).trans hw)

end Plan

theorem plan {s : ℕ} (T : Table s) : Nonempty (Plan T) := by
  obtain ⟨f,h⟩ := Blocks.choices T.valid
  exact ⟨⟨f,h⟩⟩

end
end DSA.Batch.Change
