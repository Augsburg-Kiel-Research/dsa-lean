/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxAggregate

@[expose] public section

/-!
# Equal nominal heights on the ordinary groups

Distribute the aggregate destination amounts equally among the boxes of a
group. Every one of those boxes uses the group's entire lifetime.
-/

namespace DSA.Box.Ordinary.Plan

open Finset Availability

variable {ι δ : Type} [DecidableEq ι] {X : Instance ι} {τ : ℚ}
    {J S : Finset ι} {G : Finset (Finset ι)} (P : Plan X τ J S G)

abbrev Label := (C : ↥G) × ↥(P.occupied C)

noncomputable def boxes (ht : 0 < τ) : Instance P.Label where
  start C := (onHulls X).start C.1.val.toList
  stop C := (onHulls X).stop C.1.val.toList
  height _ := τ^18
  valid C := (onHulls X).valid C.1.val.toList
  pos _ := pow_pos ht _

noncomputable def assigned (i : ↥(J \ S)) : P.Label :=
  ⟨P.owner i, ⟨P.box (P.owner i) i,mem_image_of_mem _ (P.mem_owner i)⟩⟩

theorem lifetime (ht : 0 < τ) (i : ↥(J \ S)) (t : ℚ) (ha : X.Active i t) :
    (P.boxes ht).Active (P.assigned i) t :=
  (P.active ht _ t).mpr ⟨_,P.mem_owner i,ha⟩

theorem count : Fintype.card P.Label ≤ (J \ S).card := by
  apply le_trans (b := ∑ C : ↥G, C.val.card)
  · rw [Fintype.card_sigma]
    apply sum_le_sum
    intro C _
    rw [Fintype.card_coe]
    exact (P.filled C).length
  · have he : (∑ C : ↥G, C.val.card) = (G.biUnion id).card := by
      apply Eq.trans (sum_finset_coe Finset.card G)
      symm
      apply card_biUnion
      intro C hc U hu hne
      exact disjoint_left.mpr (fun i hi hi' => hne (P.family.unique C hc U hu i hi hi'))
    rw [he,P.family.partition]

theorem internal (ht : 0 < τ) (h1 : τ ≤ 1) :
    (∀ i : ↥(J \ S), 0 ≤ P.offset (P.owner i) i ∧
      P.offset (P.owner i) i + X.height i ≤ (1+τ)*τ^18) ∧
    ∀ i j : ↥(J \ S), i ≠ j → P.assigned i = P.assigned j →
      P.offset (P.owner i) i + X.height i ≤ P.offset (P.owner j) j ∨
      P.offset (P.owner j) j + X.height j ≤ P.offset (P.owner i) i := by
  constructor
  · exact fun i => ⟨(P.filled _).bottom _ (P.mem_owner i),
      ((P.filled _).top _ (P.mem_owner i)).trans (protrusion ht h1)⟩
  · intro i j hij he
    have hc : P.owner i = P.owner j := congrArg Sigma.fst he
    have hb : P.box (P.owner i) i = P.box (P.owner j) j :=
      congrArg (fun x : P.Label => x.2.val) he
    rw [← hc] at hb ⊢
    exact (P.filled _).sep _ (P.mem_owner i) _ ((P.owner_eq j _).mp hc.symm)
      (fun he' => hij (Subtype.ext he')) hb

theorem distribute_load (ht : 0 < τ) (w : ↥G → ℚ) (t : ℚ) :
    load (P.boxes ht) (fun C => w C.1 / (P.occupied C.1).card) t = load (P.aggregate ht) w t := by
  rw [load,load,Fintype.sum_sigma]
  apply sum_congr rfl
  intro C _
  by_cases ha : (P.aggregate ht).Active C t
  · have hpos : (0 : ℚ) < (P.occupied C).card := by exact_mod_cast P.occupied_pos C
    have h' (j : ↥(P.occupied C)) : (P.boxes ht).Active ⟨C,j⟩ t := ha
    simp [ha,h',mul_div_cancel₀ _ hpos.ne']
  · have h' (j : ↥(P.occupied C)) : ¬ (P.boxes ht).Active ⟨C,j⟩ t := ha
    simp [ha,h']

theorem nominal_load (ht : 0 < τ) (t : ℚ) :
    (P.boxes ht).load t = (P.aggregate ht).load t := by
  have he : (P.boxes ht).height = fun C =>
      (P.aggregate ht).height C.1 / ((P.occupied C.1).card : ℚ) := by
    funext C
    have hpos : (0 : ℚ) < (P.occupied C.1).card := by exact_mod_cast P.occupied_pos C.1
    change τ^18 = (_ : ℚ) * τ^18 / _
    field_simp
  have hl {α : Type} [Fintype α] (Z : Instance α) :
      Z.load t = load Z Z.height t := by rw [Instance.load,Instance.live,sum_filter,load]
  rw [hl,hl,he,distribute_load]

variable [Fintype ι]

theorem total (ht : 0 < τ) (hpeak : X.peak ≤ 1) (t : ℚ) :
    (P.boxes ht).load t ≤ (∑ i ∈ here X (J \ S) t, X.height i) + 6*τ^3 := by
  rw [P.nominal_load]
  have h := (P.errors ht hpeak).total t
  have he : (restrictTo X (J \ S)).load t = ∑ i ∈ here X (J \ S) t, X.height i := by
    rw [← restrict_load]
    rw [Instance.load,Instance.live,sum_filter]
    rfl
  rw [he] at h
  linarith

theorem transfer [Fintype δ] [DecidableEq δ] (ht : 0 < τ) (hpeak : X.peak ≤ 1)
    {L : δ → ℚ → Prop} {a : ι → δ → ℚ} {o : δ}
    (ha : Allocation X L a) (ho : ∀ t, L o t) :
    ∃ b, Allocation (P.boxes ht) L b ∧ ∀ d t,
      load (P.boxes ht) (fun g => b g d) t ≤
      (∑ i ∈ here X (J \ S) t, a i d) + 2*τ^3 +
        if d = o then 4*τ^3 + Fintype.card δ * (2*(2*τ^3)) else 0 := by
  have ha' : Allocation (restrictTo X (J \ S)) L (fun i => a i.val) :=
    ⟨fun i => ha.pos i,fun i => ha.total i,fun i => ha.allowed i⟩
  obtain ⟨w,hw,hload⟩ := (P.errors ht hpeak).transfer ha' ho
  refine ⟨fun C d => w C.1 d / (P.occupied C.1).card,⟨?_,?_,?_⟩,?_⟩
  · exact fun C d => div_nonneg (hw.pos _ _) (Nat.cast_nonneg _)
  · intro C
    simp only [div_eq_mul_inv, ← sum_mul, hw.total]
    rw [← div_eq_mul_inv]
    have hpos : (0 : ℚ) < (P.occupied C.1).card := by exact_mod_cast P.occupied_pos C.1
    change (_ : ℚ) * τ^18 / _ = τ^18
    field_simp
  · intro C d hne
    exact hw.allowed C.1 d (fun h => hne (by simp [h]))
  · intro d t
    rw [← restrict_load,P.distribute_load ht (fun C => w C d)]
    exact hload d t

end DSA.Box.Ordinary.Plan
