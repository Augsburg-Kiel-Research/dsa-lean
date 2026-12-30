/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeGeometry

@[expose] public section

/-!
# Setting aside requests and recombining the strips

The addressing potential uses one offset per strip. A large request
receives the last offset within its strip, since any following request
on the path must be in a later strip.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

variable {ι : Type} {X : Instance ι} {y : ι → ℝ} {S A : Finset ι}
    {w v : ι → ι → ℝ} {B H : ℝ} {i j : ι}


namespace Scale

variable [Fintype ι] {p : Params} {s b : ℕ} (q : Scale p s b)

def Two (X : Instance ι) (y : ι → ℝ) :=
  ∀ r, Double X y (q.items X y r) (change (small p X)) b

def Weighted (X : Instance ι) (y : ι → ℝ) :=
  (∀ r, Single X y (q.items X y r) (small p X) b) ∧
  ∀ r, Double X y (q.items X y r) (weight X y (small p X) p.W) (b*p.W)

variable {q} in
theorem Two.weighted (hy : X.Fits y H) (h : q.Two X y) : q.Weighted X y :=
  ⟨fun r => (h r).single, fun r x z hx => (h r x z hx).weighted hy (w_pos p).le⟩

def toll (p : Params) (s b : ℕ) := (↑(2*len s:ℕ)*((b:ℝ)*p.W))

structure Picks (X : Instance ι) (y : ι → ℝ) where
  K : ℕ → Finset ι
  subset : ∀ r, K r ⊆ q.items X y r
  cost : ∀ r c, Budget X y ((K r).filter fun i => q.col y i = c) (weight X y (small p X) p.W)
    (toll p s b)
  removed : ∀ r t, total X (active X (q.items X y r \ K r) t) ≤ charge s b * (2*q.v)

theorem picks (hy : X.Fits y H) (h : q.Weighted X y) : Nonempty (q.Picks X y) := by
  let T := univ.image X.start
  choose table ht hr using fun r => row hy q.pos (q.spatial X y r) (h.1 r) T
  let P := fun r => Classical.choice (plan (table r))
  let K := fun r => Row.keep X (q.items X y r) (q.col y) (P r)
  have hw := (w_pos p).le
  refine ⟨K,fun _ => filter_subset _ _,?_,?_⟩
  · intro r c
    apply (hr r).cost (P r) (mul_nonneg (Nat.cast_nonneg _) hw)
      (fun _ _ _ _ _ => le_max_left _ _) _ (h.2 r) c
    intro i _ j _ ha he
    have hh := weighted_le (S := small p X) hy hw ha
    rw [change,ite_eq_left he,mul_zero] at hh
    exact le_antisymm hh (le_max_left _ _)
  · intro r
    have hv := q.vp
    apply at_starts (by positivity)
    intro t ht'
    obtain ⟨F,hF,hc⟩ := (hr r).cover (P r) t ((ht r).symm ▸ ht')
    apply le_trans (fiber_bound hc _)
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hF) (by positivity)
    · intro c _
      exact q.column hy (filter_subset_filter _ sdiff_subset) c

namespace Picks
variable {q} (k : q.Picks X y)

def retain := univ.filter fun i => q.v < X.height i ∨ i ∈ k.K (q.line y i)

theorem kept : i ∈ k.retain ↔ q.v < X.height i ∨ i ∈ k.K (q.line y i) := by
  simp [retain]

theorem deleted (hi : i ∉ k.retain) :
    X.height i ≤ q.v ∧ i ∈ q.items X y (q.line y i) \ k.K (q.line y i) := by
  rw [k.kept,not_or,not_lt] at hi
  exact ⟨hi.1,mem_sdiff.mpr ⟨q.mem.mpr ⟨rfl,hi.1⟩,hi.2⟩⟩

theorem error (hy : X.Fits y H) (hH : 1 ≤ H) (t : ℚ) :
    total X (active X (univ \ k.retain) t) ≤ p.a*H/16 := by
  apply le_trans _ (q.removed_error hH)
  have hh : (((range (⌊H*q.L⌋₊+1)).card):ℝ) ≤ 2*H*q.L := by
    have hm : 1 ≤ H*q.L := one_le_mul_of_one_le_of_one_le hH (by exact_mod_cast q.positive)
    rw [card_range]
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ H*q.L)]
  have hv := q.vp
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity))
  apply fiber_bound (f := q.line y) (fun i _ =>
    mem_range.mpr (Nat.lt_succ_of_le (q.line_bound hy i)))
  intro r _
  apply le_trans _ (k.removed r t)
  apply total_subset
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  rw [← hc]
  exact mem_filter.mpr ⟨(k.deleted (mem_sdiff.mp hi).2).2,ha⟩

def offset (r : ℕ) (c : Fin s) := (k.cost r c).potential.z

def localScore (i : ι) :=
  if q.v < X.height i then toll p s b + p.W
  else k.offset (q.line y i) (q.col y i) i

theorem local_bound (hi : i ∈ k.retain) :
    0 ≤ k.localScore i ∧ k.localScore i ≤ toll p s b + p.W := by
  have hw := w_pos p
  unfold localScore
  split
  · unfold toll; exact ⟨by positivity,le_rfl⟩
  · rename_i hn
    have h := (k.cost _ _).potential.bound i (mem_filter.mpr ⟨(k.kept.mp hi).resolve_left hn,rfl⟩)
    exact ⟨h.1,h.2.trans (le_add_of_nonneg_right hw.le)⟩

theorem same_strip (hy : X.Fits y H) (hi : i ∈ k.retain) (hj : j ∈ k.retain)
    (ha : Arc X y i j) (he : q.index y i = q.index y j) :
    k.localScore i + weight X y (small p X) p.W i j ≤ k.localScore j := by
  have hn : ¬ q.v < X.height i := fun h => (q.large hy ha h).ne he
  have hl : q.line y i = q.line y j := congrArg (· / s) he
  have hc : q.col y i = q.col y j := Fin.ext (congrArg (· % s) he)
  have hki := (k.kept.mp hi).resolve_left hn
  unfold localScore
  rw [ite_eq_right hn,← hl,← hc]
  split
  · apply add_le_add ((k.cost _ _).potential.bound i (mem_filter.mpr ⟨hki,rfl⟩)).2
    exact (weighted_le hy (w_pos p).le ha).trans
      (mul_le_of_le_one_right (w_pos p).le (change_one _ _ _))
  · rename_i hn'
    have hkj := (k.kept.mp hj).resolve_left hn'
    rw [← hl] at hkj
    exact (k.cost _ _).potential.arc i (mem_filter.mpr ⟨hki,rfl⟩) j
      (mem_filter.mpr ⟨hkj,hc.symm⟩) ha

theorem paths (hy : X.Fits y H) (hH : 1 ≤ H) :
    Budget X y k.retain (weight X y (small p X) p.W) (2*H*q.L*s*step p s b) := by
  have hw := w_pos p
  have hs : 0 ≤ step p s b := step_nonneg
  have hs' : step p s b = toll p s b + 2*p.W := rfl
  refine Potential.budget ⟨fun i => (q.index y i:ℝ)*step p s b + k.localScore i,?_,?_⟩
  · intro i hi
    have h := k.local_bound hi
    have hh : 1 ≤ H*q.L*s := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hH (by exact_mod_cast q.positive))
      (by exact_mod_cast q.pos)
    have hle : (q.index y i:ℝ)+1 ≤ 2*H*q.L*s := by linarith [q.index_bound hy i]
    exact ⟨add_nonneg (by positivity) h.1, by linarith [h.2,mul_le_mul_of_nonneg_right hle hs]⟩
  · intro i hi j hj ha
    rcases (q.index_mono ha.2.le).eq_or_lt with he|hl
    · rw [he,add_assoc]
      exact add_le_add_right (k.same_strip hy hi hj ha he) _
    · have hle : (q.index y i:ℝ)+1 ≤ q.index y j := by exact_mod_cast hl
      have hh := (weighted_le (S := small p X) hy hw.le ha).trans
        (mul_le_of_le_one_right hw.le (change_one _ _ _))
      linarith [(k.local_bound hi).2,(k.local_bound hj).1,mul_le_mul_of_nonneg_right hle hs]

end Picks
end Scale
end
end DSA.Batch.Change
