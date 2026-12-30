/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Grouping under arbitrary restrictions on destination availability

No ordering or regularity of the forbidden sets is assumed, even though the
time line is rational. We select one forbidden witness for each offending
group. Of this finite set, two witnesses suffice at any given query time.
-/

namespace DSA.Box.Availability

open Finset

variable {γ ι δ : Type} [Fintype γ] [Fintype ι] [Fintype δ]

def load (X : Instance ι) (w : ι → ℚ) (t : ℚ) :=
  ∑ i, if X.Active i t then w i else 0

def eligible (Y : Instance γ) (L : δ → ℚ → Prop) (g : γ) (d : δ) : Prop :=
  ∀ t, Y.Active g t → L d t

structure Allocation (X : Instance ι) (L : δ → ℚ → Prop) (a : ι → δ → ℚ) : Prop where
  pos : ∀ i d, 0 ≤ a i d
  total : ∀ i, ∑ d, a i d = X.height i
  allowed : ∀ i d, a i d ≠ 0 → eligible X L i d

variable {X : Instance ι} {Y : Instance γ} {L : δ → ℚ → Prop}
    {a : ι → δ → ℚ} {w : γ → ℚ} {d : δ} {t I : ℚ}

omit [Fintype ι] in
theorem Allocation.le (ha : Allocation X L a) (i : ι) (d : δ) :
    a i d ≤ X.height i := by
  rw [← ha.total i]
  exact single_le_sum (f := a i) (fun j _ => ha.pos i j) (mem_univ d)

theorem Allocation.zero (ha : Allocation X L a) (h : ¬ L d t) :
    load X (fun i => a i d) t = 0 := by
  apply sum_eq_zero
  intro i _
  split
  · rename_i hi
    exact by_contra (fun he => h (ha.allowed i d he t hi))
  · rfl

omit [Fintype δ] in
/-- Two tests shared by all groups covering the query time. -/
theorem witnesses (Y : Instance γ) (L : δ → ℚ → Prop) (d : δ) (t : ℚ) :
    ∃ u v, ∀ g, Y.Active g t → ¬ eligible Y L g d →
      (Y.Active g u ∧ ¬ L d u) ∨ (Y.Active g v ∧ ¬ L d v) := by
  classical
  let G := univ.filter (fun g => Y.Active g t ∧ ¬ eligible Y L g d)
  have pick (g : γ) (hg : g ∈ G) : ∃ w, Y.Active g w ∧ ¬ L d w := by
    have hh := (mem_filter.mp hg).2.2
    unfold eligible at hh
    obtain ⟨w,hw⟩ := not_forall.mp hh
    exact ⟨w,not_imp.mp hw⟩
  let f := fun g => if h : g ∈ G then (pick g h).choose else t
  have hf (g : γ) (hg : g ∈ G) : Y.Active g (f g) ∧ ¬ L d (f g) := by
    simpa only [f,dite_eq_left hg] using (pick g hg).choose_spec
  let A := G.filter (fun g => f g ≤ t)
  let B := G.filter (fun g => t < f g)
  have left : ∃ u, ∀ g ∈ A, Y.Active g u ∧ ¬ L d u := by
    by_cases h : A.Nonempty
    · obtain ⟨i,hi,hmax⟩ := exists_max_image A f h
      obtain ⟨hi',hit⟩ := mem_filter.mp hi
      refine ⟨f i,fun g hg => ?_⟩
      have hg' := (mem_filter.mp hg).1
      exact ⟨⟨(hf g hg').1.1.trans (hmax g hg),hit.trans_lt (mem_filter.mp hg').2.1.2⟩,
        (hf i hi').2⟩
    · exact ⟨t,fun g hg => False.elim (h ⟨g,hg⟩)⟩
  have right : ∃ v, ∀ g ∈ B, Y.Active g v ∧ ¬ L d v := by
    by_cases h : B.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image B f h
      obtain ⟨hi',hit⟩ := mem_filter.mp hi
      refine ⟨f i,fun g hg => ?_⟩
      have hg' := (mem_filter.mp hg).1
      exact ⟨⟨(mem_filter.mp hg').2.1.1.trans (lt_of_lt_of_le hit le_rfl).le,
        (hmin g hg).trans_lt (hf g hg').1.2⟩,(hf i hi').2⟩
    · exact ⟨t,fun g hg => False.elim (h ⟨g,hg⟩)⟩
  obtain ⟨u,hu⟩ := left
  obtain ⟨v,hv⟩ := right
  refine ⟨u,v,fun g hg ho => ?_⟩
  have h : g ∈ G := mem_filter.mpr ⟨mem_univ _,hg,ho⟩
  rcases le_or_gt (f g) t with he | he
  · exact Or.inl (hu g (mem_filter.mpr ⟨h,he⟩))
  · exact Or.inr (hv g (mem_filter.mpr ⟨h,he⟩))

noncomputable def removed (Y : Instance γ) (L : δ → ℚ → Prop) (w : γ → ℚ) (d : δ)
    (g : γ) : ℚ := by
  classical
  exact if eligible Y L g d then 0 else w g

omit [Fintype δ] in
theorem removed_le (Y : Instance γ) (L : δ → ℚ → Prop) (d : δ)
    (hw : ∀ g, 0 ≤ w g) (hI : 0 ≤ I) (h : ∀ t, ¬ L d t → load Y w t ≤ I) (t : ℚ) :
    load Y (removed Y L w d) t ≤ 2*I := by
  classical
  obtain ⟨u,v,hpair⟩ := witnesses Y L d t
  let test := fun r g => if Y.Active g r ∧ ¬ L d r then w g else 0
  have ht (r : ℚ) : ∑ g, test r g ≤ I := by
    by_cases hr : L d r
    · simpa [test,hr] using hI
    · simpa [test,hr,load] using h r hr
  have hn (r : ℚ) (g : γ) : 0 ≤ test r g := by
    unfold test
    split <;> first | exact hw g | exact le_rfl
  calc
    _ ≤ ∑ g, (test u g + test v g) := by
      apply sum_le_sum
      intro g _
      by_cases hg : Y.Active g t
      · rw [ite_eq_left hg,removed]
        split
        · exact add_nonneg (hn u g) (hn v g)
        · rename_i he
          rcases hpair g hg he with ha | ha
          · have hh : test u g = w g := ite_eq_left ha
            rw [hh]
            exact le_add_of_nonneg_right (hn v g)
          · have hh : test v g = w g := ite_eq_left ha
            rw [hh]
            exact le_add_of_nonneg_left (hn u g)
      · rw [ite_eq_right hg]
        exact add_nonneg (hn u g) (hn v g)
    _ ≤ 2*I := by rw [sum_add_distrib,two_mul]; exact add_le_add (ht u) (ht v)

omit [Fintype γ] in
/-- Trimming, filling short groups, and sending ineligible portions to overflow. -/
theorem normalize [DecidableEq δ] (hY : ∀ g, 0 < Y.height g) {o : δ} (ho : ∀ t, L o t)
    (raw : γ → δ → ℚ) (hr : ∀ g j, 0 ≤ raw g j) :
    ∃ b, Allocation Y L b ∧ ∀ g j, b g j ≤ raw g j +
      (if j = o then max 0 (Y.height g - ∑ d, raw g d) +
        ∑ d, removed Y L (fun i => raw i d) d g else 0) := by
  classical
  let pad := fun g => max 0 (Y.height g - ∑ d, raw g d)
  let bad := fun g j => removed Y L (fun i => raw i j) j g
  let extra := fun g => pad g + ∑ j, bad g j
  let offer := fun g j => raw g j - bad g j + if j = o then extra g else 0
  let total := fun g => pad g + ∑ d, raw g d
  have hbad (g : γ) (j : δ) : 0 ≤ bad g j ∧ bad g j ≤ raw g j := by
    unfold bad removed
    split <;> simp [hr g j]
  have hextra (g : γ) : 0 ≤ extra g :=
    add_nonneg (le_max_left _ _) (sum_nonneg (fun j _ => (hbad g j).1))
  have hpos (g : γ) (j : δ) : 0 ≤ offer g j := by
    apply add_nonneg (sub_nonneg.mpr (hbad g j).2)
    split <;> first | exact hextra g | exact le_rfl
  have ht (g : γ) : ∑ j, offer g j = total g := by
    simp [offer, sum_add_distrib, sum_sub_distrib, total, extra]
    ring
  have htot (g : γ) : Y.height g ≤ total g :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  have htpos (g : γ) := (hY g).trans_le (htot g)
  refine ⟨fun g j => Y.height g / total g * offer g j,⟨?_,?_,?_⟩,?_⟩
  · intro g j
    exact mul_nonneg (div_nonneg (hY g).le (htpos g).le) (hpos g j)
  · intro g
    rw [← mul_sum,ht,div_mul_cancel₀ _ (htpos g).ne']
  · intro g j hj
    by_cases h : j = o
    · subst j
      exact fun t _ => ho t
    · by_contra he
      simp [offer,bad,removed,he,h] at hj
  · intro g j
    apply le_trans (mul_le_of_le_one_left (hpos g j) ((div_le_one (htpos g)).mpr (htot g)))
    exact add_le_add_left (sub_le_self _ (hbad g j).1) _

variable [DecidableEq γ]

/-- Collect the contributions of labels that have the same group. -/
def collect (σ : ι → γ) (w : ι → ℚ) (g : γ) : ℚ := ∑ i, if σ i = g then w i else 0

def padding (X : Instance ι) (Y : Instance γ) (σ : ι → γ) (g : γ) :=
  max 0 (Y.height g - collect σ X.height g)

def inactive (X : Instance ι) (Y : Instance γ) (σ : ι → γ) (t : ℚ) :=
  ∑ i, if Y.Active (σ i) t ∧ ¬ X.Active i t then X.height i else 0

omit [Fintype γ] in
theorem collect_nonneg {σ : ι → γ} {f : ι → ℚ} (hf : ∀ i, 0 ≤ f i) (g : γ) :
    0 ≤ collect σ f g := by
  apply sum_nonneg
  intro i _
  split <;> first | exact hf i | exact le_rfl

omit [Fintype γ] in
theorem collect_total (ha : Allocation X L a) (σ : ι → γ) (g : γ) :
    ∑ d, collect σ (fun i => a i d) g = collect σ X.height g := by
  unfold collect
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : σ i = g
  · simp [h,ha.total]
  · simp [h]

theorem load_collect (σ : ι → γ) (f : ι → ℚ) (Y : Instance γ) (t : ℚ) :
    load Y (collect σ f) t = ∑ i, if Y.Active (σ i) t then f i else 0 := by
  unfold load collect
  have hi (g : γ) :
      (if Y.Active g t then ∑ i, if σ i = g then f i else 0 else 0) =
      ∑ i, if σ i = g then (if Y.Active g t then f i else 0) else 0 := by
    split <;> simp_all
  simp_rw [hi]
  rw [sum_comm]
  simp

theorem growth (σ : ι → γ) (f : ι → ℚ) (hf : ∀ i, 0 ≤ f i)
    (hmax : ∀ i, f i ≤ X.height i) (Y : Instance γ) (t : ℚ) :
    load Y (collect σ f) t ≤ load X f t + inactive X Y σ t := by
  rw [load_collect, load, inactive, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hy : Y.Active (σ i) t <;> by_cases hx : X.Active i t <;>
    simp [hy,hx,hf i,hmax i]

omit [DecidableEq γ] in
theorem load_add (Y : Instance γ) (v w : γ → ℚ) (t : ℚ) :
    load Y (fun g => v g + w g) t = load Y v t + load Y w t := by
  unfold load
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  split <;> simp

omit [DecidableEq γ] in
theorem load_sum (Y : Instance γ) (w : γ → δ → ℚ) (t : ℚ) :
    load Y (fun g => ∑ j, w g j) t = ∑ j, load Y (fun g => w g j) t := by
  unfold load
  rw [sum_comm (s := (univ : Finset δ))]
  apply sum_congr rfl
  intro g _
  by_cases h : Y.Active g t <;> simp [h]

omit [DecidableEq γ] in
theorem load_mono {v w : γ → ℚ} (h : ∀ g, v g ≤ w g) (t : ℚ) :
    load Y v t ≤ load Y w t := by
  apply sum_le_sum
  intro g _
  split
  · exact h g
  · exact le_rfl

/-- Two pointwise quantities suffice for the ordinary groups. The bounds
are imposed before destinations and their availability sets are chosen. -/
structure Errors (X : Instance ι) (Y : Instance γ) (σ : ι → γ) (I P : ℚ) : Prop where
  waste : ∀ t, inactive X Y σ t ≤ I
  short : ∀ t, load Y (padding X Y σ) t ≤ P

variable {σ : ι → γ} {P : ℚ}

theorem Errors.total (he : Errors X Y σ I P) (t : ℚ) :
    Y.load t ≤ X.load t + I + P := by
  have heq {α : Type} [Fintype α] (Z : Instance α) :
      Z.load t = load Z Z.height t := by rw [Instance.load,Instance.live,sum_filter,load]
  rw [heq,heq]
  have h (g : γ) : Y.height g ≤ collect σ X.height g + padding X Y σ g := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  apply (load_mono h t).trans
  rw [load_add]
  exact add_le_add ((growth σ _ (fun i => (X.pos i).le) (fun _ => le_rfl) Y t).trans
    (add_le_add_right (he.waste t) _)) (he.short t)

/-- The increase at each destination is independent of the number of slots.
Only overflow can be charged for moves or short boxes. -/
theorem Errors.transfer [DecidableEq δ] (he : Errors X Y σ I P) (ha : Allocation X L a)
    {o : δ} (ho : ∀ t, L o t) :
    ∃ b, Allocation Y L b ∧ ∀ j t, load Y (fun g => b g j) t ≤
      load X (fun i => a i j) t + I + if j = o then P + Fintype.card δ * (2*I) else 0 := by
  have hI : 0 ≤ I := by
    apply le_trans _ (he.waste 0)
    apply sum_nonneg
    intro i _
    split <;> first | exact (X.pos i).le | exact le_rfl
  let raw := fun g j => collect σ (fun i => a i j) g
  have hp (g : γ) (j : δ) : 0 ≤ raw g j := collect_nonneg (fun i => ha.pos i j) _
  have hg (j : δ) (t : ℚ) :
      load Y (fun g => raw g j) t ≤ load X (fun i => a i j) t + I :=
    (growth σ _ (fun i => ha.pos i j) (fun i => ha.le i j) Y t).trans
      (add_le_add_right (he.waste t) _)
  let bad := fun g d => removed Y L (fun i => raw i d) d g
  have hbad (d : δ) (t : ℚ) : load Y (fun g => bad g d) t ≤ 2*I := by
    apply removed_le Y L d (fun g => hp g d) hI _ t
    intro u hu
    simpa [ha.zero hu] using hg d u
  obtain ⟨b,hb,hb'⟩ := normalize Y.pos ho raw hp
  refine ⟨b,hb,fun j t => ?_⟩
  apply (load_mono (fun g => hb' g j) t).trans
  rw [load_add]
  apply add_le_add (hg j t)
  by_cases hj : j = o
  · simp only [hj,ite_true]
    have heq (g : γ) : ∑ d, raw g d = collect σ X.height g := collect_total ha σ g
    simp_rw [heq]
    change load Y (fun g => padding X Y σ g + ∑ d, bad g d) t ≤ _
    rw [load_add,load_sum]
    apply add_le_add (he.short t)
    simpa using sum_le_sum (s := (univ : Finset δ)) (fun d _ => hbad d t)
  · simp [hj,load]

end DSA.Box.Availability
