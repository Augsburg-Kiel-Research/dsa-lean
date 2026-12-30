/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitRAMMedian

@[expose] public section

/-!
# Inherited data for one node

The number of marks and the peak bound also control the *total*
number of residual labels at a node. Keeping even all residual
ancestors is cheap. This permits testing the old intervals directly
against the incoming requests.
-/
namespace DSA.Box.Fast
open Finset Algorithm
variable {ι : Type} {X : Instance ι} {b s m n d R : ℕ} {u : ℚ} {ms : List ℚ}
    {xs ys zs : List ι}

def capacity (R : ℕ) := (1+4*R)*R

theorem hits_count (hh : Hit X ms xs) (hp : Peak X R xs) :
    xs.length ≤ ms.length * R := by
  induction ms generalizing xs with
  | nil => simp [hh.empty]
  | cons m ms ih =>
    let p := active X m
    let ys := xs.filter (fun i => !p i)
    have h : Hit X ms ys := by
      intro i hi
      obtain ⟨hi,hno⟩ := List.mem_filter.mp hi
      obtain ⟨t,ht,ha⟩ := hh i hi
      rcases List.mem_cons.mp ht with rfl|ht
      · have : p i = true := decide_eq_true ha
        simp [this] at hno
      · exact ⟨t,ht,ha⟩
    have hpeak : Peak X R ys := fun t =>
      (List.filter_sublist.filter (active X t)).length_le.trans (hp t)
    have he : (xs.filter p).length + ys.length = xs.length := by
      rw [← List.length_append]
      exact (List.filter_append_perm _ _).length_eq
    have : (xs.filter p).length ≤ R := hp m
    have := ih h hpeak
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem capacity_bound (hm : 0 < m) : capacity (budget m) ≤ 2328*m^4 := by
  have hh : budget m ≤ 24*m^2 := by simpa [pow_two,Nat.mul_assoc] using budget_le hm
  have ht : 1 ≤ m^2 := Nat.pow_pos hm
  apply (Nat.mul_le_mul (show 1+4*budget m ≤ 97*m^2 by omega) hh).trans
  exact le_of_eq (by ring)

variable [DecidableEq ι] {A : Finset ι} {c : ι → ℕ}

structure Invariant (X : Instance ι) (R : ℕ) (A : Finset ι) (c : ι → ℕ) (xs : List ι) : Prop where
  sorted : Arrivals X xs
  rows : Low X R A c
  fresh : ∀ i ∈ xs, i ∉ A
  changes : (changing X A (support X xs)).card ≤ 2*R

structure Node (ι : Type) where
  marks : List ℚ
  group : Cohort ι
  carry : Finset ι
  color : ι → ℕ
  rest : List ι

def split (X : Instance ι) (b s : ℕ) (A : Finset ι) (c : ι → ℕ) (xs : List ι) : Node ι :=
  let ms := markers X A xs (median X xs)
  let p := hits X ms
  let g := balanced X b s (levels (b*s*s)) ms (xs.filter p)
  ⟨ms,g,A ∪ g.residual.toFinset,extend X A c xs g.residual,xs.filter fun i => !p i⟩

def Child (X : Instance ι) (p : Node ι) (ys : List ι) :=
  ys.Sublist p.rest ∧ ∃ k, ∀ i ∈ ys, key p.marks (X.start i) = k

structure SplitSpec (X : Instance ι) (b s R : ℕ) (A : Finset ι) (c : ι → ℕ)
    (xs : List ι) (p : Node ι) : Prop where
  correct : Correct X b s (xs.filter (hits X p.marks)) p.group
  count : p.marks.length ≤ 1+4*R
  short : p.group.residual.length ≤ capacity R
  inherits : p.carry.card ≤ A.card + capacity R
  low : Low X R p.carry p.color
  agrees : ∀ i ∈ A, p.color i = c i
  key_eq : ∀ i ∈ p.rest, ∀ t, X.Active i t → key p.marks t = key p.marks (X.start i)
  next : ∀ ys, Child X p ys → Invariant X R p.carry p.color ys ∧ ys.length ≤ xs.length/2

theorem split_spec (hb : 0 < b) (hs : 0 < s) (hR : R = budget (b*s*s))
    (h : Invariant X R A c xs) :
    SplitSpec X b s R A c xs (split X b s A c xs) := by
  let D := support X xs
  let ms := markers X A xs (median X xs)
  let p := hits X ms
  let yes := xs.filter p
  let rest := xs.filter fun i => !p i
  have hms : ms = marks X D A (median X xs) := markers_eq _ _ _ _
  have hprog : median X xs ∈ ms := by rw [hms];exact marks_progress _ _ _ _
  have hcount : ms.length ≤ 1+4*R := by rw [hms];exact marks_length _ h.changes
  have hm : ms.length < 2 ^ levels (b*s*s) := by
    rw [hR] at hcount
    exact hcount.trans_lt (marks_fit (Nat.mul_pos (Nat.mul_pos hb hs) hs))
  have hh : Hit X ms yes := fun i hi => hits_iff.mp (List.mem_filter.mp hi).2
  let g := balanced X b s (levels (b*s*s)) ms yes
  have hgood : Correct X b s yes g ∧ Peak X R g.residual := by
    rw [hR]
    exact balanced_correct hb hs _ (hms ▸ marks_sorted _ _ _ _) hm hh
  obtain ⟨hg,hpeak⟩ := hgood
  let B := g.residual.toFinset
  have hB (i : ι) (hi : i ∈ B) : i ∈ yes := hg.residual_mem (List.mem_toFinset.mp hi)
  have hz : g.residual.length ≤ capacity R :=
    (hits_count (fun i hi => hh i (hg.residual_mem hi)) hpeak).trans (Nat.mul_le_mul_right _ hcount)
  have hcap : (A ∪ B).card ≤ A.card + capacity R :=
    (card_union_le _ _).trans (Nat.add_le_add_left ((List.toFinset_card_le _).trans hz) _)
  have hext := extend_spec h.rows h.fresh (fun i hi => (List.mem_filter.mp (hg.residual_mem hi)).1)
    h.changes hpeak
  have hkey (i : ι) (hi : i ∈ rest) (t : ℚ) (ha : X.Active i t) :
      key ms t = key ms (X.start i) := by
    apply avoid_key _ ha
    intro m hmem hac
    have hey : p i = true := hits_iff.mpr ⟨m,hmem,hac⟩
    have hno := (List.mem_filter.mp hi).2
    simp [hey] at hno
  refine ⟨hg,hcount,hz,hcap,hext.1,hext.2,hkey,?_⟩
  rintro ys ⟨hy,k,hk⟩
  have hend : ∀ i ∈ changing X A D, X.start i ∈ ms ∧ X.stop i ∈ ms := by
    rw [hms]
    exact marks_endpoints _
  have hv : (changing X (A ∪ B) (gap D ms k)).card ≤ 2*R :=
    gap_bound k hend (fun i hi => hh i (hB i hi)) hpeak.here_le
  refine ⟨⟨List.Pairwise.sublist (hy.trans List.filter_sublist) h.sorted,hext.1,?_,?_⟩,
    child_half h.sorted hprog hy hk⟩
  · intro i hi hmem
    obtain ⟨hi',hno⟩ := List.mem_filter.mp (hy.subset hi)
    rcases mem_union.mp hmem with hmem | hmem
    · exact h.fresh i hi' hmem
    · have hey : p i = true := (List.mem_filter.mp (hB i hmem)).2
      change (!p i) = true at hno
      simp [hey] at hno
  · apply le_trans _ hv
    apply card_le_card (restrict_changes _)
    intro i hi t ha
    have hi' := hy.subset hi
    exact ⟨⟨i,(List.mem_filter.mp hi').1,ha⟩,(hkey i hi' t ha).trans (hk i hi)⟩

end DSA.Box.Fast
