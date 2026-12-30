/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxReuse

@[expose] public section

/-!
# Paying for auxiliary boxes

Persistent requests cover the entire call. Their destination amounts, plus
a single allowance at overflow, bound the accumulated charges at every step.
When a call opens boxes, distribute the unspent amounts in common proportions.
The resulting assignments work for the entire call and for all its children.
-/

namespace DSA.Box.Auxiliary

open Finset Availability

variable {ι δ : Type} [Fintype δ] [DecidableEq δ] (X : Instance ι)
    (L : δ → ℚ → Prop) (a : ι → δ → ℚ) (o : δ) (τ : ℚ)

noncomputable def capacity (D : ℚ → Prop) (A : Finset ι) (d : δ) : ℚ :=
  (∑ i ∈ persistent X D A, a i d) + if d = o then 3*τ else 0

/-- Aggregate amounts charged by the inherited boxes. -/
structure Paid (D : ℚ → Prop) (A : Finset ι) (k : ℕ) (w : δ → ℚ) : Prop where
  pos : ∀ d, 0 ≤ w d
  total : ∑ d, w d = (k:ℚ)*τ^18
  le : ∀ d, w d ≤ capacity X a o τ D A d
  allowed : ∀ d, w d ≠ 0 → ∀ t, D t → L d t

variable {X L a o τ} {D E : ℚ → Prop} {A S : Finset ι} {k n : ℕ} {w : δ → ℚ}

theorem capacity_total (ha : Allocation X L a) (o : δ) (τ : ℚ) (D : ℚ → Prop) (A : Finset ι) :
    ∑ d, capacity X a o τ D A d = (∑ i ∈ persistent X D A, X.height i) + 3*τ := by
  unfold capacity
  rw [sum_add_distrib,sum_comm]
  simp [ha.total]

theorem capacity_allowed (ha : Allocation X L a) (ho : ∀ t, L o t)
    {d : δ} (hc : capacity X a o τ D A d ≠ 0) {t : ℚ} (ht : D t) : L d t := by
  by_contra hn
  have hd : d ≠ o := fun h => hn (h.symm ▸ ho t)
  have he : ∑ i ∈ persistent X D A, a i d = 0 := by
    apply sum_eq_zero
    intro i hi
    exact by_contra fun h => hn (ha.allowed i d h t ((mem_persistent.mp hi).2 t ht))
  exact hc (by simp [capacity,he,hd])

theorem Paid.restrict (ha : Allocation X L a) (h : Paid X L a o τ D A k w)
    (hd : ∀ t, E t → D t) (hs : A ⊆ S) : Paid X L a o τ E S k w := by
  refine ⟨h.pos,h.total,?_,fun d he t ht => h.allowed d he t (hd t ht)⟩
  have inc : persistent X D A ⊆ persistent X E S := by
    intro i hi
    obtain ⟨hi,hp⟩ := mem_persistent.mp hi
    exact mem_persistent.mpr ⟨hs hi,fun t ht => hp t (hd t ht)⟩
  intro d
  exact (h.le d).trans (add_le_add_left
    (sum_le_sum_of_subset_of_nonneg inc (fun i _ _ => ha.pos i d)) _)

theorem Paid.load (ha : Allocation X L a) (h : Paid X L a o τ D A k w)
    {t : ℚ} (ht : D t) (d : δ) :
    w d ≤ (∑ i ∈ here X A t, a i d) + if d = o then 3*τ else 0 := by
  apply (h.le d).trans
  apply add_le_add_left
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => ha.pos i d)
  intro i hi
  obtain ⟨hi,hp⟩ := mem_persistent.mp hi
  exact mem_filter.mpr ⟨hi,hp t ht⟩

theorem Paid.opening (ha : Allocation X L a) (ho : ∀ t, L o t) (ht : 0 < τ)
    (h : Paid X L a o τ D A k w) (hn : k < n)
    (hp : (n : ℚ)*τ^18 ≤ (∑ i ∈ persistent X D A, X.height i) + 3*τ) :
    ∃ b : δ → ℚ, (∀ d, 0 ≤ b d) ∧ (∑ d, b d) = τ^18 ∧
      (∀ d, b d ≠ 0 → ∀ t, D t → L d t) ∧
      Paid X L a o τ D A n (fun d => w d + ((n-k : ℕ):ℚ)*b d) := by
  have hk : k ≤ n := hn.le
  have htotal : (∑ d, w d) + ((n-k : ℕ):ℚ)*τ^18 ≤ ∑ d, capacity X a o τ D A d := by
    rw [h.total,capacity_total ha,Nat.cast_sub hk]
    linarith
  obtain ⟨b,hb,hb',hs,hz⟩ := split_slack (by positivity) h.le
    (Nat.sub_pos_of_lt hn) htotal
  have hall (d : δ) (hne : w d + ((n-k : ℕ):ℚ)*b d ≠ 0) (t : ℚ) (ht : D t) : L d t := by
    apply capacity_allowed (A := A) (τ := τ) ha ho _ ht
    have hp : 0 ≤ w d + ((n-k : ℕ):ℚ)*b d :=
      add_nonneg (h.pos _) (mul_nonneg (Nat.cast_nonneg _) (hb _))
    exact (lt_of_le_of_ne hp (Ne.symm hne) |>.trans_le (hs d)).ne'
  refine ⟨b,hb,hb',?_,⟨fun d => add_nonneg (h.pos d)
    (mul_nonneg (Nat.cast_nonneg _) (hb d)),?_,hs,hall⟩⟩
  · intro d hd t ht
    apply capacity_allowed (A := A) (τ := τ) ha ho _ ht
    intro he
    exact hd (hz _ (le_antisymm (h.le _) (he.symm ▸ h.pos d)))
  · rw [sum_add_distrib,← mul_sum,h.total,hb',Nat.cast_sub hk]
    ring

theorem paid_root (X : Instance ι) (L : δ → ℚ → Prop) (a : ι → δ → ℚ) (o : δ)
    (ht : 0 < τ) (D : ℚ → Prop) : Paid X L a o τ D ∅ 0 (fun _ => 0) := by
  refine ⟨by simp, by simp, ?_, by simp⟩
  intro d
  simp only [capacity,persistent,filter_empty,sum_empty,zero_add]
  split <;> positivity

end DSA.Box.Auxiliary
