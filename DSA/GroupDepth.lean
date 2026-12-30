/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupPivot

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

theorem change_add (X : Instance ι) (D : ℚ → Prop) (A S : Finset ι) [DecidableEq ι] :
    changing X (A ∪ S) D ⊆ changing X A D ∪ S := by
  intro i hi
  obtain ⟨hit,hvar⟩ := mem_changing.mp hi
  obtain ⟨hi,hits⟩ := mem_touching.mp hit
  exact mem_union.mpr ((mem_union.mp hi).imp_left
    (fun ih => mem_changing.mpr ⟨mem_touching.mpr ⟨ih,hits⟩,hvar⟩))

theorem change_le [DecidableEq ι] (hd : Disjoint A S) :
    motion X E (A ∪ S) ≤ motion X E A + ∑ i ∈ S, X.height i := by
  have hh : Disjoint (changing X A E) S :=
    hd.mono_left fun _ hi => (mem_touching.mp (mem_changing.mp hi).1).1
  unfold motion
  rw [← sum_union hh]
  exact sum_le_sum_of_subset_of_nonneg (change_add ..) (fun i _ _ => (X.pos i).le)

def Levels (r : ℕ) (τ u w : ℚ) : Prop :=
  w < (2:ℚ)^((r + if u < τ then 1 else 0)/2)

theorem Levels.base {w u : ℚ} (h : Levels 0 τ u w) : w < 1 := by
  unfold Levels at h
  split at h <;> simpa using h

theorem Levels.next {r : ℕ} {u w u' w' : ℚ} (h : Levels (r+1) τ u w)
    (hw : w' ≤ w) (hlight : u < τ → w' = w/2)
    (hheavy : τ ≤ u → u' < τ) : Levels r τ u' w' := by
  unfold Levels at *
  split at h
  · rename_i hu
    rw [show (r+1+1)/2=r/2+1 by omega,pow_succ] at h
    rw [hlight hu]
    refine lt_of_lt_of_le ((div_lt_iff₀ (by decide : (0:ℚ)<2)).mpr h) ?_
    exact pow_le_pow_right₀ (by decide) (by split <;> omega)
  · rename_i hu
    rw [ite_eq_left (hheavy (not_lt.mp hu))]
    rw [add_zero] at h
    exact hw.trans_lt h

theorem Cut.depth [DecidableEq ι] {r : ℕ} {w : ℚ}
    (h : Valid X (span a b) A τ k f) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hc : Cut X A a b τ m) (he : Child (span a b) {m} E)
    (hd : Disjoint A S) (hs : ∑ i ∈ S, X.height i ≤ 7*τ^2)
    (hw : w = m-a ∨ w = b-m) (hr : Levels (r+1) τ (motion X (span a b) A) (b-a)) :
    Levels r τ (motion X E (A ∪ S)) w := by
  apply hr.next
  · rcases hw with e|e <;> linarith [hc.1,hc.2.1]
  · intro hu
    have := (ite_eq_left hu).mp hc.2.2
    rcases hw with e|e <;> linarith
  · intro hu
    have := (hc.remaining h ht h1 he).2 hu
    apply (change_le hd).trans_lt
    nlinarith

theorem left_child (h : m < b) : Child (span a b) {m} (span a m) := by
  refine ⟨fun _ ht => ⟨ht.1,ht.2.trans h⟩,?_⟩
  intro s t _ ht u hu hut
  rw [mem_singleton.mp hu] at hut
  exact False.elim (ht.2.not_ge hut)

theorem right_child (h : a < m) : Child (span a b) {m} (span m b) := by
  refine ⟨fun _ ht => ⟨h.le.trans ht.1,ht.2⟩,?_⟩
  intro s t hs _ u hu _
  rw [mem_singleton.mp hu]
  exact hs.1

theorem moving_total [DecidableEq ι] (hc : Cut X A a b τ m)
    (he : External X A (span a b)) :
    (changing X (A ∪ S) (span a m)).card + (changing X (A ∪ S) (span m b)).card ≤
    (changing X A (span a b)).card + 2*S.card := by
  have hl := left_child (a := a) hc.2.1
  have hr := right_child (b := b) hc.1
  have hd : Disjoint (changing X A (span a m)) (changing X A (span m b)) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨t,ht,ht'⟩ := (he.straddles hl.subset hi).2
    obtain ⟨s,hs,hs'⟩ := (he.straddles hr.subset hj).1
    exact ht.2.not_ge (hs.1.trans (hs'.le.trans ht'))
  have hh := card_le_card (union_subset (changing_mono X A hl.subset)
    (changing_mono X A hr.subset))
  rw [card_union_of_disjoint hd] at hh
  have := (card_le_card (change_add X (span a m) A S)).trans (card_union_le _ _)
  have := (card_le_card (change_add X (span m b) A S)).trans (card_union_le _ _)
  omega

end DSA.RAM.Grouping
