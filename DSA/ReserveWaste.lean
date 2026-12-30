/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveRemnants

/-!
# Summing the width omitted from useful parts

Fix a current index and a previous stop. Away from the exception set for
that pair, the earlier occupied cells in a current used gap are still
occupied, and short gaps with stable neighbors in one parent are selected.
All other omitted width is confined to the fringe of long earlier gaps.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {A K B : Type*} [LinearOrder A] {D : ℕ}

theorem interval_union {s t : Finset A} (hs : interval s) (ht : interval t)
    {r : A} (hr : r ∈ s) (hr' : r ∈ t) : interval (s ∪ t) := by
  intro x y z hx hz hxy hyz
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hz with hz | hz
  · exact mem_union_left _ (hs hx hz hxy hyz)
  · rcases le_total y r with h | h
    · exact mem_union_left _ (hs hx hr hxy h)
    · exact mem_union_right _ (ht hr' hz h hyz)
  · rcases le_total y r with h | h
    · exact mem_union_right _ (ht hx hr' hxy h)
    · exact mem_union_left _ (hs hr hz h hyz)
  · exact mem_union_right _ (ht hx hz hxy hyz)

variable [Fintype A]

theorem Row.find_gap (R : Row A) (i : ℕ) {s : Finset A}
    (hne : s.Nonempty) (hc : interval s) (hf : R.free i s) :
    ∃ t, R.Gap i t ∧ s ⊆ t := by
  classical
  let candidates := (univ : Finset (Finset A)).filter
    fun t => s ⊆ t ∧ interval t ∧ R.free i t
  have hs : s ∈ candidates := mem_filter.mpr ⟨mem_univ _,Subset.rfl,hc,hf⟩
  obtain ⟨t,ht,hm⟩ := candidates.exists_max_image card ⟨s,hs⟩
  obtain ⟨hst,htc,htf⟩ := (mem_filter.mp ht).2
  refine ⟨t,⟨hne.mono hst,htc,htf,?_⟩,hst⟩
  rintro v hv hfv ⟨x,hx,hx'⟩
  have htv : t ∪ v ∈ candidates := by
    refine mem_filter.mpr ⟨mem_univ _,hst.trans subset_union_left,
      interval_union htc hv hx hx',?_⟩
    intro y hy
    exact (mem_union.mp hy).elim (htf y) (hfv y)
  have he := eq_of_subset_of_card_le subset_union_left (hm _ htv)
  exact subset_union_right.trans_eq he.symm

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [Fintype A] in
theorem Demand.width_union {w : A → K} (hw : ∀ x, 0 ≤ w x)
    (s : Finset B) (sets : B → Finset A) :
    width w (s.biUnion sets) ≤ ∑ b ∈ s, width w (sets b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [width]
  | @insert b s hb ih =>
    rw [biUnion_insert, sum_insert hb]
    exact (union_bound hw _ _).trans (add_le_add le_rfl ih)

namespace Selection

variable {R : Row A} (cur : Selection R K D) (a : A → Status D) (i : Fin D)

/-- The exception set is the union of neighborhoods of changing cells
and of parent boundaries. The two conditions below state the local
properties needed off that union. -/
structure Earlier where
  row : Row A
  old : Selection row K D
  excluded : Finset A
  same_width : old.width = cur.width
  same_lower : old.lower i = cur.lower i
  kept : ∀ x, old.marked i x → i.val < (a x).threshold
  stable : ∀ x ∉ excluded, ∀ s, cur.Used a i s → x ∈ s →
    ∀ y ∈ s, row.occupied (i.val+2) y → R.occupied (i.val+2) y
  short : ∀ x ∉ excluded, ∀ t, row.Gap (i.val+2) t → x ∈ t →
    old.lower i ≤ Demand.width old.width t → Demand.width old.width t ≤ old.upper i →
      old.selected i t

/-- All current used parts that must be omitted at this index. -/
noncomputable def omitted : Finset A := by
  classical
  exact univ.filter fun x => i.val < (a x).threshold ∧ ∃ s, cur.Used a i s ∧ x ∈ s

namespace Earlier

variable {cur a i} (E : Earlier cur a i)

noncomputable def long : Finset (Finset A) := by
  classical
  exact univ.filter fun t => E.row.Gap (i.val+2) t ∧ E.old.upper i < Demand.width E.old.width t

noncomputable def cover : Finset A :=
  E.excluded ∪ E.long.biUnion (E.row.fringe (i.val+1))

theorem covered {x : A} (hx : x ∈ cur.omitted a i) (hm : E.old.marked i x) : x ∈ E.cover := by
  classical
  by_cases he : x ∈ E.excluded
  · exact mem_union_left _ he
  obtain ⟨s,hs,hxs⟩ := (mem_filter.mp hx).2.2
  have hg := cur.gap _ _ hs.1
  have hf : E.row.free (i.val+2) s := fun y hy ho =>
    hg.free y hy (E.stable x he s hs hxs y hy ho)
  obtain ⟨t,ht,hsub⟩ := E.row.find_gap _ hg.nonempty hg.convex hf
  rcases remnant hs E.kept hm hxs E.same_width.symm E.same_lower.symm ht hsub with
    ⟨hl,hu,hn⟩ | ⟨hl,hf⟩
  · exact False.elim (hn (E.short x he t ht (hsub hxs) hl hu))
  · exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,hl⟩,hf⟩)

theorem bound (h₁ : ∑ x, cur.width x ≤ 1) {cell : K} (hc : 0 ≤ cell)
    (hv : 0 < E.old.upper i)
    (hcell : ∀ x, Demand.width cur.width
      (univ.filter fun y => E.row.cell (i.val+1) x = E.row.cell (i.val+1) y) ≤ cell) :
    Demand.width cur.width E.cover ≤
      Demand.width cur.width E.excluded + 2*cell/E.old.upper i := by
  classical
  apply (Demand.union_bound cur.nonneg _ _).trans
  apply add_le_add le_rfl
  apply (Demand.width_union cur.nonneg _ _).trans
  apply Demand.fringe_budget E.row (i.val+1) E.long _ cur.nonneg h₁ hv hc _ hcell
  · intro s hs
    exact (mem_filter.mp hs).2.1
  · intro s hs
    rw [← E.same_width]
    exact (mem_filter.mp hs).2.2.le

end Earlier

/-- Charge each omitted atom to one of the masks that raised its threshold.
The same atom may be covered by several older masks. -/
theorem omitted_bound [Fintype B] (old : B → Earlier cur a i)
    (hc : ∀ x, i.val < (a x).threshold → ∃ b, (old b).old.marked i x)
    {cost : K} (h : ∀ b, Demand.width cur.width (old b).cover ≤ cost) :
    Demand.width cur.width (cur.omitted a i) ≤ (Fintype.card B : K) * cost := by
  classical
  have sub : cur.omitted a i ⊆ univ.biUnion (fun b => (old b).cover) := by
    intro x hx
    obtain ⟨b,hb⟩ := hc x (mem_filter.mp hx).2.1
    exact mem_biUnion.mpr ⟨b,mem_univ _,(old b).covered hx hb⟩
  apply (Demand.width_mono cur.nonneg sub).trans
  apply (Demand.width_union cur.nonneg _ _).trans
  apply (sum_le_sum (s := univ) (fun b _ => h b)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]

end Selection

/-- Comparison of inverse powers without any transcendental estimates. -/
theorem inverse_compare {c S : K} (hS : 0 < S) (m n : ℕ) (h : c ≤ S^m) :
    c / S^(m+n) ≤ 1 / S^n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,pow_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem omitted_arithmetic {p D S : K} (hS : 8 ≤ S)
    (hp : 0 ≤ p) (hp' : p ≤ S) (hd : 0 ≤ D) (hd' : D ≤ S) :
    p * D * ((1+32*S^56) * (1/S^120) + 8/S^42 + 1/S^7) ≤ (1/S)^4 := by
  have hs : 0 < S := by linarith
  have h₁ : 1 ≤ S := by linarith
  have h₂ : (1+32*S^56) ≤ S^113 := by
    have hu : 1 ≤ S^56 := one_le_pow₀ h₁
    have ha : 33 ≤ S^57 := by
      apply le_trans _ (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 57))
      nlinarith
    rw [show 113 = 57+56 by decide,pow_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ S^56))
    linarith
  have hx : (1+32*S^56) * (1/S^120) ≤ 1/S^7 := by
    rw [← mul_div_assoc,mul_one]
    exact inverse_compare hs 113 7 h₂
  have hy : 8 / S^42 ≤ 1/S^7 :=
    inverse_compare hs 35 7 (hS.trans (le_self_pow₀ h₁ (by decide)))
  have hz : p * D * 3 ≤ S^3 := by
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul hp' hd' hd hs.le) (by linarith) (by norm_num) (by positivity)
  have hc : (1+32*S^56) * (1/S^120) + 8/S^42 + 1/S^7 ≤ 3*(1/S^7) := by
    linarith
  apply (mul_le_mul_of_nonneg_left hc (mul_nonneg hp hd)).trans
  rw [← mul_assoc, ← mul_div_assoc, mul_one, div_pow, one_pow]
  exact inverse_compare hs 3 4 hz

end DSA.Reserve
