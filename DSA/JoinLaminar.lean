/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOneSlot

@[expose] public section

/-!
# A laminar side

Order equal lifetimes by index. Each outside request below the top
of the strip is preceded exactly by its strict ancestors, including
earlier copies of its own lifetime. At every slot of the request all
these predecessors are active.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [Naming ι] {X : Instance ι} {t H D c : ℚ} {y : ι → ℚ}

def Contains (X : Instance ι) (i j : ι) :=
  X.start i ≤ X.start j ∧ X.stop j ≤ X.stop i

def Laminar (X : Instance ι) (S : Finset ι) :=
  ∀ i ∈ S, ∀ j ∈ S, X.Meet i j → Contains X i j ∨ Contains X j i

def nesting (X : Instance ι) (i : ι) : ℚ ×ₗ ℚ := toLex (X.start i,-X.stop i)

def Above (X : Instance ι) (i j : ι) :=
  Contains X i j ∧ rank X (nesting X) i < rank X (nesting X) j

noncomputable def higher (X : Instance ι) (t : ℚ) (i : ι) :=
  (side X t false).filter fun j => Above X j i

noncomputable def down (X : Instance ι) (t H : ℚ) (i : ι) :=
  H - mass X (higher X t i) - X.height i

variable {i j : ι}

theorem ordered_ancestors (hl : Laminar X (side X t false)) (hi : i ∈ side X t false)
    (hj : j ∈ side X t false) (hm : X.Meet i j) (hn : i ≠ j) :
    Above X i j ∨ Above X j i := by
  have step {u v : ι} (hh : Contains X v u)
      (he : rank X (nesting X) u < rank X (nesting X) v) : Above X u v := by
    have hu := rank_tag he.le
    rw [nesting,nesting,Prod.Lex.toLex_le_toLex] at hu
    rcases hu with hs|⟨hs,ht⟩
    · exact False.elim (hh.1.not_gt hs)
    · exact ⟨⟨hs.le,neg_le_neg_iff.mp ht⟩,he⟩
  rcases hl i hi j hj hm with hh|hh <;>
      rcases lt_or_gt_of_ne ((rank_inj X (nesting X)).ne hn) with he|he
  · exact Or.inl ⟨hh,he⟩
  · exact Or.inr (step hh he)
  · exact Or.inl (step hh he)
  · exact Or.inr ⟨hh,he⟩

theorem down_step (hi : i ∈ side X t false) (hh : Above X i j) (H : ℚ) :
    down X t H j + X.height j ≤ down X t H i := by
  have hs : insert i (higher X t i) ⊆ higher X t j := by
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact mem_filter.mpr ⟨hi,hh⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨h₁,⟨h₂.1.1.trans hh.1.1,hh.1.2.trans h₂.1.2⟩,h₂.2.trans hh.2⟩
  have he := mass_mono X hs
  rw [mass,mass,sum_insert (fun h => lt_irrefl _ (mem_filter.mp h).2.2)] at he
  unfold down mass
  linarith

theorem down_bound (hi : i ∈ side X t false) (H : ℚ) :
    H-X.peak + mass X (present X (X.live t) (sample X false i)) ≤ down X t H i := by
  let A := present X (X.live t) (sample X false i)
  let C := insert i (higher X t i)
  have he : C ⊆ side X t false := insert_subset hi (filter_subset _ _)
  have hd : Disjoint C A :=
    disjoint_left.mpr (fun _ hc ha => outside (he hc) (mem_filter.mp ha).1)
  have hs : C ∪ A ⊆ X.live (sample X false i) := by
    intro j hj
    apply X.mem_live.mpr
    rcases mem_union.mp hj with hj|hj
    · rcases mem_insert.mp hj with rfl|hj
      · exact seen _ _ _
      · have hk := (mem_filter.mp hj).2.1
        exact ⟨hk.1.trans (seen X false i).1,(seen X false i).2.trans_le hk.2⟩
    · exact (mem_filter.mp hj).2
  have hh := (mass_mono X hs).trans (X.load_le_peak _)
  rw [mass,sum_union hd] at hh
  unfold C at hh
  rw [sum_insert (fun h => lt_irrefl _ (mem_filter.mp h).2.2)] at hh
  unfold down mass
  unfold A at hh
  linarith

theorem laminar_pass (hl : Laminar X (side X t false)) (hd : 0 ≤ D)
    (hh : X.peak+D ≤ H)
    (hc : ∀ i ∈ side X t false, ∀ j ∈ present X (X.live t) (sample X false i),
      y j + X.height j ≤ mass X (present X (X.live t) (sample X false i))+D) :
    Extension X t H y false (down X t H) := by
  refine ⟨fun i hi => ?_,fun i _ => ?_,fun i hi j hj hn hm => ?_,fun i hi j hj hm => ?_⟩
  · apply le_trans _ (down_bound hi H)
    exact add_nonneg (by linarith) (mass_nonneg _ _)
  · unfold down
    linarith [mass_nonneg X (higher X t i)]
  · exact (ordered_ancestors hl hi hj hm hn).symm.imp (fun h => down_step hj h _)
      (fun h => down_step hi h _)
  · right
    apply (hc i hi j (mem_filter.mpr ⟨hj,central hi hj hm⟩)).trans
    apply le_trans _ (down_bound hi H)
    linarith

theorem laminar_side (hl : Laminar X (side X t false)) (hc : 0 < c)
    (hr : ∀ i ∈ side X t true, X.height i = c) :
    X.Feasible ((X.peak+4*width X.peak c+5*c : ℚ):ℝ) := by
  obtain ⟨hw,hs,_⟩ := width_ok X.peak_nonneg hc
  obtain ⟨u,hu⟩ := right_pass hc hw hs hr le_rfl
  refine combine (z := down X t (X.peak+4*width X.peak c+5*c)) (stack (rank_inj _ _) (by linarith) _) ?_ hu
  exact laminar_pass hl (D := 2*width X.peak c) (by linarith) (by linarith)
    (fun i hi j hj => bucket_prefix hw ((last_lt X i).le.trans (left.mp hi)) hj)

theorem laminar_alone (hl : Laminar X (side X t false)) (hr : side X t true = ∅) :
    X.Feasible X.peak := by
  have hu : Extension X t X.peak (old X t) true (fun _ => 0) := by
    constructor <;> simp [hr]
  refine combine (z := down X t X.peak) (stack (rank_inj _ _) le_rfl _) ?_ hu
  apply laminar_pass hl (D := 0) le_rfl (by simp)
  intro i hi j hj
  rw [add_zero]
  exact left_prefix ((last_lt X i).le.trans (left.mp hi)) hj

end DSA.Join.Pivot
