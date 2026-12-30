/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeMain

@[expose] public section

/-!
# Four groups and the cost of retaining the order

The two queues are indexed from zero. The first member of a pair
has Boolean tag true, the second has tag false.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


theorem bit_iff : bit S i = true ↔ i ∈ S := by simp [bit]

namespace Four
variable {n : ℕ} {p : Params} {s b : ℕ}
abbrev Job (n : ℕ) := Fin n × Bool

structure Data (p : Params) (n : ℕ) where
  h : ℚ
  pos : 0 < h
  many : 3 ≤ n
  peak : (n+1/2:ℚ)*h = 1
  low : h/2 ≤ p.u
  high : p.u < h

def number (p : Params) := ⌊3/(4*p.u)⌋₊

theorem data (q : Scale p s b) : ∃ d : Data p (number p), (d.h:ℝ) ≤ q.v := by
  let n := number p
  have hp := p.up
  have hu : p.u ≤ p.W/8 := by
    have hh := p.qv (k := 1) p.queues
    have hw : p.a*p.W ≤ p.W := mul_le_of_le_one_left p.wp.le (by linarith [p.lim])
    push_cast at hh
    linarith [p.uv,p.wp]
  have hs : p.u ≤ 1/8 := by linarith [p.wl]
  have h₁ : (n:ℚ)*(4*p.u) ≤ 3 := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have h₂ : 3 < ((n:ℚ)+1)*(4*p.u) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hn : 3 ≤ n := by
    by_contra! h
    have h' : (n:ℚ) < 3 := by exact_mod_cast h
    nlinarith
  let h := 1/((n:ℚ)+1/2)
  have hm : 0 < (n:ℚ)+1/2 := by positivity
  have ha : h/2 ≤ p.u := by
    apply (div_le_iff₀ (by norm_num : (0:ℚ) < 2)).mpr
    exact (div_le_iff₀ hm).mpr (by linarith)
  have hb : p.u < h := (lt_div_iff₀ hm).mpr (by linarith)
  refine ⟨⟨h,one_div_pos.mpr hm,hn,by change ((n:ℚ)+1/2)*h = _; unfold h; field_simp,ha,hb⟩,?_⟩
  apply le_trans _ q.w_le
  exact_mod_cast (show h ≤ p.W by linarith [p.wp])

namespace Data
variable (d : Data p n)

def instanceOf : Instance (Job n) where
  start i := if i.2 then 0 else 2*i.1.val+2
  stop i := if i.2 then 2*i.1.val+3 else 2*n+2
  height i := if i.2 then d.h/2 else d.h
  valid i := by
    have hi : (i.1.val:ℚ) < n := by exact_mod_cast i.1.isLt
    split <;> linarith [Nat.cast_nonneg (α := ℚ) i.1.val]
  pos _ := by split <;> linarith [d.pos]

theorem queues : Queue.Compatible d.instanceOf Prod.snd := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  change u = v at h
  subst v
  cases u <;> simp [instanceOf]

theorem class_eq (i : Job n) : bit (small p d.instanceOf) i = i.2 := by
  apply Bool.eq_iff_iff.mpr
  rw [bit_iff]
  rw [small,mem_filter]
  rcases i with ⟨i,u⟩
  cases u <;> simp [instanceOf,d.low,d.high.not_ge]

theorem hp : 0 < (d.h:ℝ) := by exact_mod_cast d.pos

def top := 3*(n:ℝ)*d.h/2

theorem lt_two : d.top < 2 := by
  have hh : ((n:ℝ)+1/2)*d.h = 1 := by simpa using congrArg (fun x : ℚ => (x:ℝ)) d.peak
  unfold top
  linarith [d.hp]

def addr (rev : Bool) (i : Job n) : ℝ :=
  i.1.val * (3*(d.h:ℝ)/2) +
    if rev then (if i.2 then d.h else 0) else (if i.2 then 0 else d.h/2)

theorem local_bounds (rev : Bool) (i : Job n) :
    i.1.val * (3*(d.h:ℝ)/2) ≤ d.addr rev i ∧
    d.addr rev i + d.instanceOf.height i ≤ (i.1.val+1:ℝ) * (3*(d.h:ℝ)/2) := by
  rcases i with ⟨i,u⟩
  cases rev <;> cases u <;> constructor <;> simp [instanceOf,addr] <;> linarith [d.hp,d.pos]

theorem ordered (rev : Bool) (i j : Job n) (h : i.1 < j.1) :
    d.addr rev i + d.instanceOf.height i ≤ d.addr rev j := by
  apply (d.local_bounds rev i).2.trans
  apply le_trans _ (d.local_bounds rev j).1
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.1.val+1 ≤ j.1.val from h))
    (by linarith [d.hp])

theorem fits (rev : Bool) : d.instanceOf.Fits (d.addr rev) d.top := by
  have hh := d.hp
  refine ⟨by unfold top; positivity,fun i => (le_trans (by positivity) (d.local_bounds _ i).1),?_,?_⟩
  · intro i
    apply (d.local_bounds rev i).2.trans
    unfold top
    have hle : (i.1.val:ℝ)+1 ≤ n := by exact_mod_cast i.1.isLt
    nlinarith
  · rintro ⟨i,a⟩ ⟨j,b⟩ hn _
    rcases lt_trichotomy i j with h|h|h
    · exact Or.inl (d.ordered rev _ _ h)
    · subst j
      cases rev <;> cases a <;> cases b <;>
        simp [addr,instanceOf] at hn ⊢
    · exact Or.inr (d.ordered rev _ _ h)

theorem mono (rev : Bool) (i j : Job n) (hl : d.addr rev i < d.addr rev j) :
    i.1 ≤ j.1 := by
  by_contra! h
  linarith [d.ordered rev j i h,d.instanceOf.height_pos j]

end Data
end Four
end
end DSA.Batch.Change
