/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeCyclic

@[expose] public section

/-!
# Upper bound after moving the terminal individuals
-/
namespace DSA.Batch.Change.Fronts
open Finset
open scoped Classical
noncomputable section

variable {p : Params} {m n c : ℕ}

namespace Data
variable (d : Data p m n c)

theorem envelope (i : Job m n) :
    blockId c i * (p.W:ℝ) ≤ d.fixed i ∧ d.fixed i + d.instanceOf.height i ≤ blockId c i * p.W + p.W := by
  obtain ⟨hl,hu⟩ := d.block_bounds i
  have hh : (i.1.val:ℝ)+1 ≤ (blockId c i+1:ℝ)*c := by
    exact_mod_cast (show i.1.val+1 ≤ (blockId c i+1)*c from hu)
  have he : (blockId c i:ℝ)*c ≤ i.1.val := by exact_mod_cast hl
  rw [← d.block]
  constructor
  · linarith [(d.local_bounds i).1,mul_le_mul_of_nonneg_right he d.hp.le]
  · linarith [(d.local_bounds i).2,mul_le_mul_of_nonneg_right hh d.hp.le]

theorem same_block {V : Finset (Job m n)} {t : ℚ} (ht : ∀ i ∈ V, d.instanceOf.Active i t)
    {r : ℕ} (hr : ∀ i ∈ V, blockId c i = r) : total d.instanceOf V ≤ p.W := by
  have hw := Scale.w_pos p
  have hh := Contact.between d.fit V ht
    (show r*(p.W:ℝ) ≤ r*p.W+p.W by linarith)
    (fun i hi => by rw [← hr i hi]; exact d.envelope i)
  linarith

theorem diff_mem {α : Type} {A B : Finset α} {i : α} (h : i ∈ A \ B) : i ∈ A ∧ i ∉ B := mem_sdiff.mp h

theorem upper (hm : 2 ≤ p.M) : benchmark p d.instanceOf ≤ 1 + 2*p.W := by
  have hw := Scale.w_pos p
  apply Columns.bound
  refine ⟨le_rfl,by positivity,d.shifted,d.within,d.individual hm,d.keep,filter_subset _ _,
    dest c,fun r => r*(p.W:ℝ),?_,d.inside,d.free,?_,?_⟩
  · intro r s he
    have hh {r s : ℕ} (h : r < s) : r*(p.W:ℝ)+p.W ≤ s*p.W := by
      have hh : (r:ℝ)+1 ≤ s := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right hh hw.le]
    exact (lt_or_gt_of_ne he).imp hh hh
  · intro r t
    apply d.same_block (r := r+1) (t := t)
      (fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2)
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    have hl := (mem_filter.mp (mem_filter.mp hi).1).2.1
    unfold dest at h
    omega
  · intro t
    let V : Finset ℕ := {0,p.M-1}
    have hv : V.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    have hc : (V.card:ℝ) ≤ 2 := by exact_mod_cast hv
    apply le_trans _ (mul_le_mul_of_nonneg_right hc hw.le)
    apply fiber_bound (f := blockId c)
    · intro i hi
      obtain ⟨hi,hn⟩ := diff_mem (mem_filter.mp hi).1
      have hl := d.block_lt i
      have hh : ¬ (1 ≤ blockId c i ∧ blockId c i + 1 < p.M) :=
        fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      simp [V]
      omega
    · intro r _
      exact d.same_block (t := t) (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
        (fun _ hi => (mem_filter.mp hi).2)

end Data
end
end DSA.Batch.Change.Fronts
