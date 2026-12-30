/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveDemand

/-!
# Width outside useful parts of a gap

A point with threshold above j was covered at some previous stop.
Consider a used gap inside a free gap of that previous stop. The previous
gap cannot have been selected. If it is long, a previously marked point
can only lie in a cell crossing its boundary. The widths of all such
fringes can be charged to disjoint earlier gaps.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {A K : Type*} {D : ℕ}

namespace Grid

variable {G : Grid A D}

def covers (j : Fin D) (x : A) : Decision G → Prop
  | none => False
  | some (M,_) => M.covered j x

theorem reached (a : A → Status D) (moves : List (Decision G))
    {x : A} {j : Fin D} (h : j.val < (process a moves x).threshold) :
    j.val < (a x).threshold ∨ ∃ m ∈ moves, covers j x m := by
  induction moves generalizing a with
  | nil => exact Or.inl h
  | cons m tail ih =>
    rcases ih (applyDecision a m) h with ha | ⟨d,hd,hc⟩
    · cases m with
      | none => exact Or.inl ha
      | some p =>
        obtain ⟨M,z⟩ := p
        rw [applyDecision,resample,Status.threshold_renew,lt_max_iff,M.high_iff] at ha
        rcases ha with ha | ha
        · exact Or.inl ha
        · exact Or.inr ⟨_,List.mem_cons_self,ha⟩
    · exact Or.inr ⟨d,List.mem_cons_of_mem _ hd,hc⟩

theorem retains (a : A → Status D) (moves : List (Decision G))
    {x : A} {j : Fin D} (h : j.val < (a x).threshold ∨ ∃ m ∈ moves, covers j x m) :
    j.val < (process a moves x).threshold := by
  induction moves generalizing a with
  | nil => exact h.resolve_right (by simp)
  | cons m tail ih =>
    apply ih (applyDecision a m)
    rcases h with ha | ⟨d,hd,hc⟩
    · cases m with
      | none => exact Or.inl ha
      | some p =>
        obtain ⟨M,z⟩ := p
        left
        rw [applyDecision,resample,Status.threshold_renew]
        exact ha.trans_le (le_max_left _ _)
    · rcases List.mem_cons.mp hd with rfl | hd
      · cases d with
        | none => exact False.elim hc
        | some p =>
          obtain ⟨M,z⟩ := p
          left
          rw [applyDecision,resample,Status.threshold_renew]
          exact ((M.high_iff j x).mpr hc).trans_le (le_max_right _ _)
      · exact Or.inr ⟨d,hd,hc⟩

end Grid

namespace Row

variable [LinearOrder A] {R : Row A} {i : ℕ} {s t : Finset A}

theorem Gap.equal (h : R.Gap i s) (h' : R.Gap i t) {x : A} (hs : x ∈ s) (ht : x ∈ t) :
    s = t :=
  Subset.antisymm (h'.maximal s h.convex h.free ⟨x,ht,hs⟩)
    (h.maximal t h'.convex h'.free ⟨x,hs,ht⟩)

/-- The part of an interval that lies in a cell also meeting its exterior. -/
def fringe [Fintype A] (R : Row A) (i : ℕ) (s : Finset A) :=
  s.filter (fun x => ∃ y, y ∉ s ∧ R.cell i x = R.cell i y)

end Row

namespace Selection

variable [LinearOrder A] [Field K] [LinearOrder K]
  {R R' : Row A} {B : Selection R K D} {B' : Selection R' K D}
  {a : A → Status D} {i : Fin D} {s t : Finset A}

/-- The current useful atom excludes selection of the entire containing
gap in any earlier period whose mask is still reflected in the threshold. -/
theorem not_old {B' : Selection R' K D} (hu : B.Used a i s)
    (hkeep : ∀ x, B'.marked i x → i.val < (a x).threshold)
    (hsub : s ⊆ t) : ¬ B'.selected i t := by
  intro ht
  obtain ⟨_,x,hx,hx',_⟩ := hu
  exact not_lt.mpr hx' (hkeep x (Or.inr ⟨t,ht,x,hsub hx,rfl⟩))

variable [Fintype A]

theorem fringe_of_marked (hg : R.Gap (i.val+2) t) (hn : ¬ B.selected i t)
    {x : A} (hx : x ∈ t) (hm : B.marked i x) : x ∈ R.fringe (i.val+1) t := by
  apply mem_filter.mpr
  refine ⟨hx,?_⟩
  rcases hm with ⟨y,hy,he⟩ | ⟨s',hs,y,hy,he⟩
  · exact ⟨y,fun h => hg.free y h ⟨y,hy,rfl⟩,he⟩
  · refine ⟨y,?_,he⟩
    intro ht
    have eq := (B.gap i s' hs).equal hg hy ht
    exact hn (eq ▸ hs)

variable [IsStrictOrderedRing K]

/-- Short unselected gaps are the only interior exception. In particular
the lower size cutoff is never responsible for rejection. -/
theorem remnant {x : A} (hu : B.Used a i s)
    (hkeep : ∀ z, B'.marked i z → i.val < (a z).threshold)
    (hm : B'.marked i x) (hx : x ∈ s)
    (hw : B.width = B'.width) (hlo : B.lower i = B'.lower i)
    (hg : R'.Gap (i.val+2) t) (hsub : s ⊆ t) :
    (B'.lower i ≤ Demand.width B'.width t ∧ Demand.width B'.width t ≤ B'.upper i ∧
      ¬ B'.selected i t) ∨
    (B'.upper i < Demand.width B'.width t ∧ x ∈ R'.fringe (i.val+1) t) := by
  have hn := not_old hu hkeep hsub
  rcases le_or_gt (Demand.width B'.width t) (B'.upper i) with h | h
  · refine Or.inl ⟨?_,h,hn⟩
    rw [← hw,← hlo]
    exact (B.limits i s hu.1).1.trans (Demand.width_mono B.nonneg hsub)
  · exact Or.inr ⟨h,fringe_of_marked hg hn (hsub hx) hm⟩

end Selection

namespace Demand

variable [LinearOrder A] [Fintype A] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- At most the two cells containing the extreme atoms of an interval
can meet its fringe. -/
theorem fringe_width (R : Row A) (i : ℕ) {s : Finset A}
    (hne : s.Nonempty) (hconv : interval s)
    {w : A → K} (hw : ∀ x, 0 ≤ w x)
    {cell : K} (hc : ∀ x, width w (univ.filter fun y => R.cell i x = R.cell i y) ≤ cell) :
    width w (R.fringe i s) ≤ 2*cell := by
  let l := s.min' hne
  let r := s.max' hne
  let C := fun x => univ.filter fun y => R.cell i x = R.cell i y
  have sub : R.fringe i s ⊆ C l ∪ C r := by
    intro x hx
    obtain ⟨hm,y,hy,he⟩ := mem_filter.mp hx
    have hl : l ≤ x := min'_le _ _ hm
    have hr : x ≤ r := le_max' _ _ hm
    rcases le_total y x with h | h
    · have hyl : y ≤ l := le_of_not_gt fun hlt =>
        hy (hconv (min'_mem _ _) hm hlt.le h)
      have eq := R.convex i hyl hl he.symm
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm.trans he.symm⟩)
    · have hry : r ≤ y := le_of_not_gt fun hlt =>
        hy (hconv hm (max'_mem _ _) h hlt.le)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(R.convex i hr hry he).symm⟩)
  rw [two_mul]
  exact ((width_mono hw sub).trans (union_bound hw _ _)).trans (add_le_add (hc l) (hc r))

/-- Aggregate cost of all long-gap fringes at one scale and level. -/
theorem fringe_budget (R : Row A) (i : ℕ) (gaps : Finset (Finset A))
    (hg : ∀ s ∈ gaps, R.Gap (i+1) s)
    {w : A → K} (hw : ∀ x, 0 ≤ w x) (h₁ : ∑ x, w x ≤ 1)
    {v cell : K} (hv : 0 < v) (hc : 0 ≤ cell)
    (hlong : ∀ s ∈ gaps, v ≤ width w s)
    (hcell : ∀ x, width w (univ.filter fun y => R.cell i x = R.cell i y) ≤ cell) :
    ∑ s ∈ gaps, width w (R.fringe i s) ≤ 2*cell/v := by
  have dis : Set.PairwiseDisjoint (↑gaps : Set (Finset A)) id := by
    intro s hs t ht hne
    exact disjoint_left.mpr fun _ hx hy => hne ((hg _ hs).equal (hg _ ht) hx hy)
  have size : (gaps.card : K) * v ≤ 1 := by
    have h := sum_le_sum hlong
    rw [sum_const,nsmul_eq_mul] at h
    apply h.trans
    have ht := (width_mono hw (subset_univ (gaps.biUnion id))).trans h₁
    unfold width at *
    rw [sum_biUnion dis] at ht
    exact ht
  apply (sum_le_sum (s := gaps) (fun s hs => fringe_width R i (hg s hs).nonempty
    (hg s hs).convex hw hcell)).trans
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ hv]
  have h := mul_le_mul_of_nonneg_right size hc
  linarith

end Demand

end DSA.Reserve
