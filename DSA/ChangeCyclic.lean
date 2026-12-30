/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeLanes

@[expose] public section

/-!
# Cyclic displacement of terminal lanes and the free-column inequalities
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Data
variable (d : Data p m n c)

def rotate (c : ℕ) (i : Fin m) :=
  if 2*c ≤ i.val then i.val - 2*c else m+i.val-2*c

def shifted (i : Job m n) : ℝ :=
  (if i.2.1 then i.1.val else rotate c i.1)*(d.h:ℝ)

theorem rotation (i : Fin m) : rotate c i < m := by
  unfold rotate
  split <;> omega

theorem injective (hm : 2*c ≤ m) : Function.Injective (rotate (m := m) c) := by
  intro i j h
  unfold rotate at h
  apply Fin.ext
  split at h <;> split at h <;> omega

include d in
theorem many (hm : 2 ≤ p.M) : 2*c ≤ m := by
  exact (Nat.mul_le_mul_right _ hm).trans_eq d.count.symm

theorem left_of {i j : ℕ} (h : i < j) : i*(d.h:ℝ) + (d.h:ℝ) ≤ j*(d.h:ℝ) := by
  have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hh d.hp.le]

theorem within (i : Job m n) (hi : i ∉ small p d.instanceOf) :
    0 ≤ d.shifted i ∧ d.shifted i + d.instanceOf.height i ≤ 1 := by
  have hp := d.hp
  have hh : d.instanceOf.height i = d.h := by
    rw [is_small] at hi
    simp [instanceOf,hi]
  rw [hh]
  unfold shifted
  refine ⟨by positivity,?_⟩
  apply le_trans _ d.full.le
  exact d.left_of (by split; exact i.1.isLt; exact rotation _)

theorem individual (hm : 2 ≤ p.M) (i : Job m n) (hi : i ∉ small p d.instanceOf)
    (j : Job m n) (hj : j ∉ small p d.instanceOf) (hn : i ≠ j) (ht : d.instanceOf.Meet i j) :
    Separate (d.shifted i) (d.instanceOf.height i) (d.shifted j) (d.instanceOf.height j) := by
  rw [is_small] at hi hj
  rcases i with ⟨i,a,_|u⟩ <;> rcases j with ⟨j,b,_|v⟩ <;> simp at hi hj
  have he : a = b := by
    have hh : (i.val:ℚ) < m := by exact_mod_cast i.isLt
    have hk : (j.val:ℚ) < m := by exact_mod_cast j.isLt
    cases a <;> cases b <;> simp [Instance.Meet,instanceOf] at ht ⊢ <;>
      linarith [Nat.cast_nonneg (α := ℚ) i.val,Nat.cast_nonneg (α := ℚ) j.val]
  subst b
  have hn' : i ≠ j := by rintro rfl; exact hn rfl
  have hl : (if a then i.val else rotate c i) ≠ (if a then j.val else rotate c j) := by
    split
    · exact fun h => hn' (Fin.ext h)
    · exact fun h => hn' (injective (d.many hm) h)
  exact (lt_or_gt_of_ne hl).imp d.left_of d.left_of

def blockId (c : ℕ) (i : Job m n) := i.1.val / c
def dest (c : ℕ) (i : Job m n) := blockId c i - 1
def keep := (small p d.instanceOf).filter fun i => 1 ≤ blockId c i ∧ blockId c i + 1 < p.M

include d in
theorem block_bounds (i : Job m n) : blockId c i * c ≤ i.1.val ∧
    i.1.val < (blockId c i + 1)*c := by
  exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul d.cp).mp (Nat.lt_succ_self _)⟩

include d in
theorem block_lt (i : Job m n) : blockId c i < p.M := by
  apply (Nat.div_lt_iff_lt_mul d.cp).mpr
  exact i.1.isLt.trans_eq d.count

theorem inside (i : Job m n) (hi : i ∈ d.keep) :
    0 ≤ dest c i * (p.W:ℝ) ∧ dest c i * (p.W:ℝ) + p.W ≤ 1 := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
  have hh : (p.M:ℝ)*p.W = 1 := by
    have := p.count
    unfold Params.W
    push_cast
    field_simp
  have hp := Scale.w_pos p
  have hu : (dest c i:ℝ)+1 ≤ p.M := by
    exact_mod_cast (show dest c i+1 ≤ p.M by unfold dest; omega)
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right hu hp.le]⟩

theorem free (i : Job m n) (hi : i ∈ d.keep) (j : Job m n) (hj : j ∉ small p d.instanceOf)
    (ht : d.instanceOf.Meet i j) :
    Separate (d.shifted j) (d.instanceOf.height j) (dest c i * p.W) p.W := by
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
  rw [is_small] at hi hj
  have hd : dest c i + 1 = blockId c i := by unfold dest; omega
  have hmid : (blockId c i+1)*c ≤ m-c := by
    have h := Nat.mul_le_mul_right c (show blockId c i+2 ≤ p.M from h₂)
    rw [Nat.add_mul,← d.count] at h
    rw [Nat.add_mul]
    omega
  let k := if j.2.1 then j.1.val else rotate c j.1
  have hj' : d.instanceOf.height j = d.h := by simp [instanceOf,hj]
  have hδ : dest c i * c + c = blockId c i*c := by
    simpa [Nat.add_mul] using congrArg (· * c) hd
  have hn : k < dest c i*c ∨ blockId c i*c ≤ k := by
    by_contra! h
    have hh := d.block_bounds i
    have hk : (blockId c i+1)*c = blockId c i*c+c := by rw [Nat.add_mul,one_mul]
    rcases i with ⟨i,a,_|u⟩ <;> rcases j with ⟨j,b,_|v⟩ <;> simp at hi hj
    cases b
    · have h' : (i.val:ℚ)+1 ≤ j.val := by
        have hh' : i.val+1 ≤ j.val := by
          simp [k,rotate] at h
          split at h <;> simp at hh <;> omega
        exact_mod_cast hh'
      cases a <;> dsimp [Instance.Meet,instanceOf] at ht <;> linarith [Nat.cast_nonneg (α := ℚ) m]
    · have h' : (j.val:ℚ)+1 ≤ i.val := by
        simp [k] at h
        have hh' : j.val+1 ≤ i.val := by simp at hh; omega
        exact_mod_cast hh'
      cases a <;> dsimp [Instance.Meet,instanceOf] at ht <;> linarith [Nat.cast_nonneg (α := ℚ) m]
  rw [hj',← d.block]
  change Separate (k*(d.h:ℝ)) _ _ _
  rcases hn with hl|hr
  · have hh := d.left_of hl
    push_cast at hh
    exact Or.inl (by linarith)
  · have hh : (dest c i:ℝ)*c+c ≤ k := by exact_mod_cast hδ.trans_le hr
    exact Or.inr (by linarith [mul_le_mul_of_nonneg_right hh d.hp.le])

end Data
end
end DSA.Batch.Change.Fronts
