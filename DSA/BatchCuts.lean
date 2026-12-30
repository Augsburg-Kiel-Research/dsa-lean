/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BatchActive

@[expose] public section

/-!
# Two exceptional batches per queue

One endpoint cut can split at most one batch. The same proof applies to
a slot and to the two endpoints of a rectangle's time interval.
-/
namespace DSA.Batch
open Finset
open scoped Classical

structure Window where
  left : ℝ
  right : ℝ

variable {ι β : Type}

def Contains (J : Window) (X : Instance ι) (i : ι) :=
  J.left ≤ X.start i ∧ (X.stop i : ℝ) ≤ J.right

def Window.live (J : Window) (t : ℚ) := J.left ≤ t ∧ (t:ℝ) < J.right

theorem Contains.live {J : Window} {X : Instance ι} {i : ι} {t : ℚ}
    (h : Contains J X i) (hi : X.Active i t) : J.live t :=
  ⟨h.1.trans (by exact_mod_cast hi.1),lt_of_lt_of_le (by exact_mod_cast hi.2) h.2⟩

variable [LinearOrder β]

structure Hulls (X : Instance ι) (Y : Instance β) (m : β → Finset ι) : Prop where
  overlap : ∀ b, ∀ i ∈ m b, Y.start b ≤ X.start i ∧ X.stop i ≤ Y.stop b
  first : ∀ b, ∃ i ∈ m b, Y.start b = X.start i
  last : ∀ b, ∃ i ∈ m b, Y.stop b = X.stop i
  order : ∀ b c, b < c → ∀ i ∈ m b, ∀ j ∈ m c,
    X.start i ≤ X.start j ∧ X.stop i ≤ X.stop j

variable {X : Instance ι} {Y : Instance β} {m : β → Finset ι}

theorem Hulls.ordered (h : Hulls X Y m) : Ordered Y := by
  constructor
  · intro b c hbc
    rcases hbc.eq_or_lt with rfl | hl
    · exact le_rfl
    obtain ⟨i,hi,he⟩ := h.first b
    obtain ⟨j,hj,hj'⟩ := h.first c
    rw [he,hj']
    exact (h.order b c hl _ hi _ hj).1
  · intro b c hbc
    rcases hbc.eq_or_lt with rfl | hl
    · exact le_rfl
    obtain ⟨i,hi,he⟩ := h.last b
    obtain ⟨j,hj,hj'⟩ := h.last c
    rw [he,hj']
    exact (h.order b c hl _ hi _ hj).2

variable [Fintype β]

noncomputable def cut (m : β → Finset ι) (P : ι → Prop) :=
  univ.filter fun b => (∃ i ∈ m b, P i) ∧ (∃ j ∈ m b, ¬ P j)

omit [LinearOrder β] in
theorem in_cut {P : ι → Prop} {b : β}
    (h : (∃ i ∈ m b, P i) ∧ (∃ j ∈ m b, ¬ P j)) : b ∈ cut m P :=
  mem_filter.mpr ⟨mem_univ _,h⟩

theorem cut_le_one {P : ι → Prop}
    (hp : ∀ b c, b < c → ∀ i ∈ m b, ∀ j ∈ m c, P j → P i) :
    (cut m P).card ≤ 1 := by
  have hn (b c : β) (hb : b ∈ cut m P) (hc : c ∈ cut m P) : ¬ b < c := by
    obtain ⟨i,hi,hni⟩ := (mem_filter.mp hb).2.2
    obtain ⟨j,hj,hpj⟩ := (mem_filter.mp hc).2.1
    exact fun h => hni (hp _ _ h _ hi _ hj hpj)
  exact card_le_one.mpr fun b hb c hc => le_antisymm (not_lt.mp (hn c b hc hb))
    (not_lt.mp (hn b c hb hc))

noncomputable def missing (X : Instance ι) (Y : Instance β) (m : β → Finset ι) (t : ℚ) :=
  (Y.live t).filter fun b => ∃ i ∈ m b, ¬ X.Active i t

noncomputable def lost (X : Instance ι) (Y : Instance β) (m : β → Finset ι) (J : Window) :=
  univ.filter fun b => ¬Contains J Y b ∧ ∃ i ∈ m b, Contains J X i

theorem Hulls.missing_le (h : Hulls X Y m) (t : ℚ) : (missing X Y m t).card ≤ 2 := by
  let A := fun i => X.start i ≤ t
  let B := fun i => X.stop i ≤ t
  have ha : (cut m A).card ≤ 1 := cut_le_one fun b c hl i hi j hj hj' =>
    (h.order b c hl i hi j hj).1.trans hj'
  have hb : (cut m B).card ≤ 1 := cut_le_one fun b c hl i hi j hj hj' =>
    (h.order b c hl i hi j hj).2.trans hj'
  refine le_trans (card_le_card ?_) ((card_union_le (cut m A) (cut m B)).trans (Nat.add_le_add ha hb))
  intro b hmem
  obtain ⟨ht,i,hi,hni⟩ := mem_filter.mp hmem
  obtain ⟨hl,hr⟩ := Y.mem_live.mp ht
  by_cases hs : X.start i ≤ t
  · obtain ⟨j,hj,he⟩ := h.last b
    exact mem_union_right _ (in_cut ⟨⟨i,hi,le_of_not_gt (fun e => hni ⟨hs,e⟩)⟩,
      ⟨j,hj,not_le.mpr (hr.trans_eq he)⟩⟩)
  · obtain ⟨j,hj,he⟩ := h.first b
    exact mem_union_left _ (in_cut ⟨⟨j,hj,he.ge.trans hl⟩,⟨i,hi,hs⟩⟩)

theorem Hulls.lost_le (h : Hulls X Y m) (J : Window) : (lost X Y m J).card ≤ 2 := by
  let A := fun i => (X.start i:ℝ) < J.left
  let B := fun i => (X.stop i:ℝ) ≤ J.right
  have ha : (cut m A).card ≤ 1 := cut_le_one fun b c hl i hi j hj hj' =>
    lt_of_le_of_lt (by exact_mod_cast (h.order b c hl i hi j hj).1) hj'
  have hb : (cut m B).card ≤ 1 := cut_le_one fun b c hl i hi j hj hj' =>
    le_trans (by exact_mod_cast (h.order b c hl i hi j hj).2) hj'
  refine le_trans (card_le_card ?_) ((card_union_le (cut m A) (cut m B)).trans (Nat.add_le_add ha hb))
  intro b hmem
  obtain ⟨hn,i,hi,hl,hr⟩ := (mem_filter.mp hmem).2
  by_cases hs : J.left ≤ Y.start b
  · obtain ⟨j,hj,he⟩ := h.last b
    have hh : ¬ (Y.stop b:ℝ) ≤ J.right := fun e => hn ⟨hs,e⟩
    rw [he] at hh
    exact mem_union_right _ (in_cut ⟨⟨i,hi,hr⟩,⟨j,hj,hh⟩⟩)
  · obtain ⟨j,hj,he⟩ := h.first b
    rw [he] at hs
    exact mem_union_left _ (in_cut ⟨⟨j,hj,lt_of_not_ge hs⟩,⟨i,hi,not_lt.mpr hl⟩⟩)

end DSA.Batch
