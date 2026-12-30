/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMEmit
public import DSA.GroupCohortRAMArrange
public import DSA.GroupArea

@[expose] public section

namespace DSA.RAM.Grouping.Cohort
open Exact Exact.Term
open scoped DSA.RAM.Block

/-!
# Weighted cohort splitting on the exact RAM

Two stable sorts and prefix scans compute scaled ranks. A third sort
separates the residuals and identifies the ordinary cells. A reverse
scan recovers the last input position of each cell, and one last stable
sort emits the exact order of the high-level `splitCohort` procedure.

The `cost_bound` counts all four sorts, scans and output writes. The
word cap `U` depends on the global scales and the index range. Only
the current cohort is scanned.
-/

def cohort := arrange ▷ publish

def cost (n s h k : ℕ) := arrangeCost k (U n s h) + publishCost k

theorem cost_bound (n s h k : ℕ) :
    cost n s h k ≤ 160*(k+1)*((U n s h).size+1) := by
  have hh := VectorSort.cost_bound k (U n s h)
  simp only [cost,arrangeCost,rankCost,markCost,sortCost,publishCost,Nat.mul_add,
    Nat.add_mul,Nat.mul_one] at *
  rw [Nat.mul_assoc 16 k] at hh
  rw [Nat.mul_assoc 160 k]
  omega

def work (n a : ℕ) := Scratch n a (fun d => tmp d ∨ results d)

variable {ι : Type} {B n s w h a i j d : ℕ} {X : Instance ι} {τ z : ℚ}
    {tag : ι ↪ ℕ} {m t : Mem} {rs xs : List ι} {gs : List (List ι)}

theorem work.reg (ha : loc 0 n ≤ a) (hi : i < 128) (h₁ : i ≠ 5)
    (h₂ : i < 14 ∨ 30 ≤ i) (h₃ : i < 97 ∨ 102 ≤ i) : ¬work n a i := by
  rintro (he|he|he|he|⟨d,j,_,_,_,rfl⟩) <;> unfold loc at * <;> omega

theorem work.col (ha : loc 0 n ≤ a) (hd : d < 32)
    (h₁ : d ≠ 5) (h₂ : d < 7 ∨ 12 ≤ d) (hi : i < n) : ¬work n a (loc d i) := by
  rintro (he|he|he|he|⟨d',j,hd',hp,hj,he⟩) <;> unfold loc at * <;> try omega
  unfold tmp geom results at hp
  omega

theorem work.after (ha : loc 0 n ≤ a) (hi : a+3*n ≤ i) : ¬work n a i := by
  rintro (he|he|he|he|⟨d,j,hd,_,hj,rfl⟩) <;> unfold loc at * <;> omega

structure Output (tag : ι ↪ ℕ) (rs : List ι) (gs : List (List ι)) (t : Mem) : Prop where
  length : t 5 = rs.length
  rows : ArrayOf t 5 tag rs
  count : t 14 = gs.length
  total : t 15 = gs.flatten.length
  labels : ArrayOf t 7 tag gs.flatten
  numbers : ∀ i (hi : i < (Cohort.numbers gs 0).length),
    t (loc 8 i) = (Cohort.numbers gs 0)[i]

theorem numbers_length (gs : List (List ι)) (j : ℕ) :
    (numbers gs j).length = gs.flatten.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih => simp [numbers,ih]

theorem Col.eq_array (h : Col m d (rs.map tag)) : ArrayOf m d tag rs := by
  intro i hi
  have he := h i (by simpa using hi)
  rw [List.getElem_map] at he
  exact he

theorem array_eq_col (h : ArrayOf m d tag rs) : Col m d (rs.map tag) := by
  intro i hi
  rw [List.getElem_map,h]

variable [DecidableEq ι]

theorem run {D : Data ι B} (I : Words) (h : Input D m) :
    ∃ t, Runs B I cohort m t (cost D.n D.s D.h D.xs.length) ∧ Area (work D.n D.a) m t ∧
      Output D.tag (splitCohort D.X D.tag D.τ D.xs).1 (splitCohort D.X D.tag D.τ D.xs).2 t := by
  obtain ⟨u,hu,h₁,hk,ho,hs⟩ := arrange_spec I h
  obtain ⟨t,ht,h₂,hr⟩ :=
    publish_spec I (h.preserve h₁ (by unfold tmp geom;decide)) hk ho (stream_perm D)
  obtain ⟨p,hp⟩ := render_stream D hs
  rw [hp] at hr
  rw [split_eq]
  exact ⟨t,hu.seq ht,(h₁.mono fun _ h => .inl h).trans (h₂.mono fun _ h => .inr h),
    hr.length,hr.rr.eq_array,hr.count,hr.total,hr.names.eq_array,hr.ids⟩

omit [DecidableEq ι] in
theorem cohort_length (hx : xs.Nodup) (hb : ∀ i ∈ xs, tag i < n) : xs.length ≤ n := by
  have hs : (xs.map tag).toFinset ⊆ Finset.range n := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr (hb _ ha)
  simpa [List.toFinset_card_of_nodup (hx.map tag.injective)] using Finset.card_le_card hs

theorem cohort_sum [Fintype ι] (hx : xs.Nodup) (hp : X.peak ≤ 1) (hm : ∀ i ∈ xs, X.Active i z) :
    (xs.map X.height).sum ≤ 1 := by
  rw [← List.sum_toFinset _ hx]
  have hs : xs.toFinset ⊆ X.live z := by
    intro i hi
    exact X.mem_live.mpr (hm i (List.mem_toFinset.mp hi))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (X.pos j).le)).trans
    ((X.load_le_peak z).trans hp)

/-- The input label column is 6. Residual labels occupy column 5.
Ordinary labels and zero-based group numbers occupy columns 7 and 8.
The workspace pointer in register 96 survives the entire command. -/
theorem spec [Fintype ι] (I : Words) (hp : X.peak ≤ 1) (hp' : 0 < τ)
    (hx : xs.Nodup) (hm : ∀ i ∈ xs, X.Active i z) (hb : ∀ i ∈ xs, tag i < n)
    (hs : 0 < s) (hw : 0 < w) (ha : loc 0 n ≤ a) (hB : U n s h ≤ B)
    (h₈ : m 8 = s) (h₉ : m 9 = h) (h₁₀ : m 10 = n)
    (h₁₁ : Code s (τ^3) (m 11)) (h₁₂ : Code s (τ^6) (m 12))
    (h₁₃ : m 13 = xs.length) (h₉₆ : m 96 = a) (h₆ : ArrayOf m 6 tag xs)
    (hu : ∀ i ∈ xs, Code s (X.height i) (m (loc 2 (tag i))))
    (hl : ∀ i ∈ xs, Code w (X.start i) (m (loc 3 (tag i))))
    (hr : ∀ i ∈ xs, Code w (X.stop i) (m (loc 4 (tag i))))
    (hl' : ∀ i ∈ xs, m (loc 3 (tag i)) ≤ h)
    (hr' : ∀ i ∈ xs, m (loc 4 (tag i)) ≤ h) :
    ∃ t, Runs B I cohort m t (cost n s h xs.length) ∧ Area (work n a) m t ∧
      Output tag (splitCohort X tag τ xs).1 (splitCohort X tag τ xs).2 t := by
  let D : Data ι B := ⟨X,tag,xs,n,s,h,w,a,τ,hw,hs,hp',hB,ha,hx,cohort_length hx hb,hb,
    cohort_sum hx hp hm⟩
  exact run (D := D) I ⟨h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₉₆,array_eq_col h₆,hu,hl,hr,hl',hr'⟩

end DSA.RAM.Grouping.Cohort
