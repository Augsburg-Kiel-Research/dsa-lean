/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ComparisonTheorem
public import DSA.BoxExpand

@[expose] public section

/-!
# Grouping at peak one

The integer reduction chooses its boxes once, before making any guess
about the optimum. The ungrouped requests keep their original heights
until the final rounding. A box layout records a fixed recovery map.
-/

namespace DSA.Reduction
open Finset Parameters Parameters.Trial Box

variable {ι γ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {Y : Instance γ}

def small (X : Instance ι) (D : ℕ) := univ.filter fun i => X.height i ≤ tiny D
def rest (X : Instance ι) (D : ℕ) := univ.filter fun i => ¬ X.height i ≤ tiny D

theorem mem_small {i : ι} : i ∈ small X D ↔ X.height i ≤ tiny D := by simp [small]
theorem mem_rest {i : ι} : i ∈ rest X D ↔ tiny D < X.height i := by simp [rest]

abbrev Labels (X : Instance ι) (D : ℕ) (γ : Type) := ↥(rest X D) ⊕ γ

def objects (X : Instance ι) (D : ℕ) (Y : Instance γ) : Instance (Labels X D γ) :=
  combine (Ordinary.restrictTo X (rest X D)) Y

theorem group (hd : 1024 ≤ D) (hp : X.peak ≤ 1) :
    ∃ (γ : Type) (_ : Fintype γ) (Y : Instance γ),
      Compressed X (tau D) (small X D) Y := by
  apply compress (tau_pos hd) (tau_small hd) hp
  intro i hi
  exact (mem_small.mp hi).trans_eq (by simp [tiny,tinyDen,tau])

variable [Fintype γ] (hc : Compressed X (tau D) (small X D) Y)

include hc in
theorem cardinality : Fintype.card (Labels X D γ) ≤ Fintype.card ι := by
  rw [Fintype.card_sum,Fintype.card_coe]
  apply (Nat.add_le_add_left hc.count _).trans
  rw [add_comm,small,rest,card_filter_add_card_filter_not,card_univ]

include hc in
theorem minimum (hd : 1024 ≤ D) : ∀ i, tiny D ≤ (objects X D Y).height i := by
  rintro (i|b)
  · exact (mem_rest.mp i.property).le
  · exact (tiny_box hd).trans_eq (hc.height b).symm

include hc in
theorem peak (hp : X.peak ≤ 1) : (objects X D Y).peak ≤ 1 + 6*tau D := by
  apply Instance.peak_le
  intro t
  rw [objects,combine_total]
  apply (add_le_add le_rfl (hc.total t)).trans
  rw [← add_assoc,load_eq (Ordinary.restrictTo _ _)]
  refine add_le_add_left (le_trans ?_ ((X.load_le_peak t).trans hp)) _
  have he := Ordinary.restrict_load X (rest X D) X.height t
  apply le_of_eq
  refine (congrArg (· + (∑ i ∈ Box.here X (small X D) t, X.height i)) he).trans ?_
  rw [Box.here,Box.here,sum_filter,sum_filter,add_comm,small,rest,sum_filter_add_sum_filter_not,load_eq]
  rfl

variable (l : Box.Layout X (tau D) (small X D) Y)

def host (i : ι) : Labels X D γ :=
  if h : X.height i ≤ tiny D then .inr (l.host ⟨i,mem_small.mpr h⟩)
  else .inl ⟨i,mem_rest.mpr (not_le.mp h)⟩

def offset (i : ι) : ℚ :=
  if h : X.height i ≤ tiny D then l.offset ⟨i,mem_small.mpr h⟩ else 0

omit [Fintype γ] in
theorem expansion (hd : 1024 ≤ D) :
    Sweep.Expansion X (objects X D Y) (1+tau D) (host l) (offset l) := by
  have ht := tau_pos hd
  refine ⟨by positivity,?_,?_,?_⟩
  · intro i t ha
    unfold host
    split
    · exact l.lifetime _ t ha
    · exact ha
  · intro i
    unfold host offset
    split
    · exact l.within _
    · change 0 ≤ (0:ℚ) ∧ 0 + X.height i ≤ (1+tau D) * X.height i
      rw [zero_add]
      exact ⟨le_rfl,le_mul_of_one_le_left (X.pos i).le (by linarith)⟩
  · intro i j hn hm he
    unfold host at he
    unfold offset
    split_ifs at he ⊢ <;> simp only [Sum.inl.injEq,Sum.inr.injEq] at he
    · exact l.sep _ _ (fun h => hn (congrArg Subtype.val h)) hm he
    · exact (hn (congrArg Subtype.val he)).elim

end DSA.Reduction
