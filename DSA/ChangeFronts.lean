/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeFour

@[expose] public section

/-!
# Opposite fronts on equal-width lanes
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

abbrev Job (m n : ℕ) := Fin m × Bool × Option (Fin n)

structure Data (p : Params) (m n c : ℕ) where
  count : m = p.M*c
  cp : 0 < c
  np : 0 < n
  h : ℚ
  pos : 0 < h
  unit : m*h = 1
  bound : 1/(c:ℚ) ≤ p.a
  medium : p.u < h
  copies : h/n ≤ p.u

def count (p : Params) := ⌈1/p.a⌉₊
def lanes (p : Params) := p.M * count p
def height (p : Params) := p.W / count p
def copies (p : Params) := ⌈height p/p.u⌉₊

theorem data (p : Params) : ∃ d : Data p (lanes p) (copies p) (count p), d.h = height p := by
  have hp := p.pos
  have hw := p.wp
  have hc : 0 < count p := Nat.ceil_pos.mpr (by positivity)
  have hc' : 0 < (count p:ℚ) := Nat.cast_pos.mpr hc
  have hh : 0 < height p := div_pos hw hc'
  have hu := p.up
  have hn : 0 < copies p := Nat.ceil_pos.mpr (by positivity)
  refine ⟨⟨rfl,hc,hn,_,hh,?_,?_,?_,?_⟩,rfl⟩
  · have := p.count
    unfold lanes height Params.W
    push_cast
    field_simp
  · rw [div_le_iff₀ hc',mul_comm,← div_le_iff₀ hp]
    exact Nat.le_ceil _
  · unfold height
    rw [lt_div_iff₀ hc']
    have hk : (count p:ℚ) < 1/p.a + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₁ : (count p:ℚ)*p.a < 2 := by
      have := (lt_div_iff₀ hp).mp (show (count p:ℚ)-1 < 1/p.a by linarith)
      linarith [p.lim]
    have h₂ : p.B ≤ p.W/32 := by
      have hz := p.qv (k := 1) p.queues
      have h := mul_le_of_le_one_left p.wp.le (by linarith [p.lim] : p.a ≤ 1)
      push_cast at hz
      unfold Params.V at hz
      nlinarith [p.bp]
    unfold Params.u
    nlinarith [mul_lt_mul_of_pos_right h₁ p.bp]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hn),mul_comm,← div_le_iff₀ hu]
    exact Nat.le_ceil _

namespace Data
variable (d : Data p m n c)

include d in
theorem mp : 0 < m := d.count.symm ▸ Nat.mul_pos p.count d.cp

theorem hp : 0 < (d.h:ℝ) := by exact_mod_cast d.pos

theorem full : (m:ℝ)*d.h = 1 := by exact_mod_cast d.unit

theorem block : (c:ℝ)*d.h = p.W := by
  have hm := p.count
  have hh := d.full
  rw [show (m:ℝ) = p.M*(c:ℝ) by exact_mod_cast d.count] at hh
  unfold Params.W
  push_cast
  field_simp
  linarith

theorem thin : (p.M:ℝ)*d.h ≤ p.a := by
  have hs : 1/(c:ℝ) ≤ p.a := by simpa using (Rat.cast_le (K := ℝ)).mpr d.bound
  have hh := d.full
  rw [show (m:ℝ) = p.M*(c:ℝ) by exact_mod_cast d.count] at hh
  have hc := d.cp
  apply le_trans _ hs
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem lane {s b : ℕ} (q : Scale p s b) : (d.h:ℝ) ≤ q.v := by
  apply le_trans _ q.w_le
  rw [← d.block]
  exact le_mul_of_one_le_left d.hp.le (by exact_mod_cast d.cp)

def instanceOf : Instance (Job m n) where
  start i := match i.2.1, i.2.2 with
    | true, none => 0
    | true, some _ => i.1.val+1
    | false, some _ => m+i.1.val+1
    | false, none => 2*m+i.1.val+1
  stop i := match i.2.1, i.2.2 with
    | true, none => i.1.val+1
    | true, some _ => m+i.1.val+1
    | false, some _ => 2*m+i.1.val+1
    | false, none => 3*m+1
  height i := if i.2.2.isSome then d.h/n else d.h
  valid := by
    rintro ⟨i,a,k⟩
    have hh : (i.val:ℚ) < m := by exact_mod_cast i.isLt
    cases a <;> cases k <;> dsimp <;> linarith [Nat.cast_nonneg (α := ℚ) i.val]
  pos _ := by
    have := d.np
    have := d.pos
    split <;> positivity

theorem queues : Queue.Compatible d.instanceOf (fun i => i.2.2.isSome) := by
  rintro ⟨i,a,u⟩ ⟨j,b,v⟩ h
  have hi : (i.val:ℚ) < m := by exact_mod_cast i.isLt
  have hj : (j.val:ℚ) < m := by exact_mod_cast j.isLt
  have hi' := Nat.cast_nonneg (α := ℚ) i.val
  have hj' := Nat.cast_nonneg (α := ℚ) j.val
  cases a <;> cases b <;> cases u <;> cases v <;>
    simp [instanceOf] at h ⊢ <;> intros <;> first | omega | linarith

theorem is_small (i : Job m n) : i ∈ small p d.instanceOf ↔ i.2.2.isSome := by
  rw [small,mem_filter]
  rcases i with ⟨i,a,u⟩
  cases u <;> simp [instanceOf,d.medium.not_ge,d.copies]

theorem class_eq (i : Job m n) : bit (small p d.instanceOf) i = i.2.2.isSome :=
  Bool.eq_iff_iff.mpr (bit_iff.trans (d.is_small i))

end Data
end
end DSA.Batch.Change.Fronts
