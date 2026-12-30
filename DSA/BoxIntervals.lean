/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxComponents

@[expose] public section

/-!
# Auxiliary intervals and their internal placements

Each temporal component gives an actual DSA request. The active components
inject into the open rows at every slot. Membership in an auxiliary box
fixes its internal placement independently of the destination assignment.
-/

namespace DSA.Box.Auxiliary

open Finset Availability

variable {ι : Type} (X : Instance ι) (S : Finset ι) (r : ι → ℕ)

/-- Labels of the auxiliary boxes. -/
abbrev Label := ↥(components X S r)

variable {X S r} {τ : ℚ} {n : ℚ → ℕ}

noncomputable def member (C : Label X S r) : ι := (component_nonempty C.property).choose

theorem member_mem (C : Label X S r) : member C ∈ C.val :=
  (component_nonempty C.property).choose_spec

noncomputable def row (C : Label X S r) : ℕ := r (member C)

theorem row_eq {C : Label X S r} {i : ι} (hi : i ∈ C.val) : row C = r i :=
  component_row C.property (member_mem C) hi

noncomputable def intervals (X : Instance ι) (S : Finset ι) (r : ι → ℕ) (ht : 0 < τ) :
    Instance (Label X S r) where
  start C := (onHulls X).start C.val.toList
  stop C := (onHulls X).stop C.val.toList
  height _ := τ^18
  valid C := (onHulls X).valid C.val.toList
  pos _ := pow_pos ht _

theorem active_iff (ht : 0 < τ) (C : Label X S r) (t : ℚ) :
    (intervals X S r ht).Active C t ↔ ∃ i ∈ C.val, X.Active i t := by
  have hn : C.val.toList ≠ [] :=
    List.ne_nil_of_mem (mem_toList.mpr (member_mem C))
  exact (onHulls_active X hn t).trans (component_hull C.property t)

theorem row_injective (ht : 0 < τ) (t : ℚ) :
    Set.InjOn row (↑((intervals X S r ht).live t) : Set (Label X S r)) := by
  intro C hc U hu he
  obtain ⟨i,hi,ha⟩ := (active_iff _ _ _).mp ((intervals X S r ht).mem_live.mp hc)
  obtain ⟨j,hj,hb⟩ := (active_iff _ _ _).mp ((intervals X S r ht).mem_live.mp hu)
  exact Subtype.ext (join_if_meet C.property U.property hi hj
    ((row_eq hi).symm.trans (he.trans (row_eq hj))) (X.meet_of_active ha hb))

/-- The state output by the root recursion. -/
abbrev Root (X : Instance ι) (τ : ℚ) (S : Finset ι) (r : ι → ℕ) (n : ℚ → ℕ) :=
  Fragment X τ (fun _ => True) ∅ 0 (fun _ => 0) S r n

theorem row_open (h : Root X τ S r n) (ht : 0 < τ) {C : Label X S r} {t : ℚ}
    (hc : C ∈ (intervals X S r ht).live t) : row C < n t := by
  obtain ⟨i,hi,ha⟩ := (active_iff _ _ _).mp ((intervals X S r ht).mem_live.mp hc)
  rw [row_eq hi]
  exact h.holds i (component_of C.property hi).1 t trivial ha

theorem cost_le (h : Root X τ S r n) (ht : 0 < τ) (t : ℚ) {w : ℕ → ℚ}
    (hw : ∀ j < n t, 0 ≤ w j) :
    ∑ C ∈ (intervals X S r ht).live t, w (row C) ≤ ∑ j ∈ range (n t), w j := by
  rw [← sum_image (row_injective ht t)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j hj _ => hw _ (mem_range.mp hj))
  intro j hj
  obtain ⟨C,hc,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (row_open h ht hc)

theorem individual_load (h : Root X τ S r n) (C : Label X S r) (t : ℚ) :
    amount X C.val.toList t ≤ τ^18 := by
  classical
  have he : amount X C.val.toList t = ∑ i ∈ here X C.val t, X.height i := by
    rw [amount,← List.sum_toFinset _ (nodup_toList _),toList_toFinset,here,sum_filter]
  rw [he]
  by_cases hn : (here X C.val t).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    have hh : row C < n t := by
      rw [row_eq hi]
      exact h.holds i (component_of C.property hi).1 t trivial ha
    apply le_trans _ (h.bound t trivial _ hh)
    have inc : here X C.val t ⊆ here X S t :=
      here_mono (fun _ hx => (component_of C.property hx).1) _
    apply le_trans _ (added_mono X inc r (row C))
    apply sum_le_sum
    intro j hj
    exact le_of_eq (ite_eq_left (row_eq (C := C) (mem_filter.mp hj).1).symm).symm
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

theorem inside (h : Root X τ S r n) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hh : ∀ i ∈ S, X.height i ≤ τ^40) (C : Label X S r) :
    ∃ y, Inside X ((1+τ)*τ^18) C.val.toList y := by
  have ht1 : τ ≤ 1 := by linarith
  have hp : 8 ≤ order τ := (show 8 ≤ 32 by omega).trans (order_ge ht ht1)
  have he := auxiliary_small ht h1
  have hp0 : 0 < order τ := by omega
  have hc : 0 < rho τ * τ^18 := mul_pos (rho_pos ht) (pow_pos ht _)
  obtain ⟨gs,hg,hload⟩ := pointwise hp hc (xs := C.val.toList)
    (X := X) (fun i hi => (hh _ (component_of C.property (mem_toList.mp hi)).1).trans he)
  apply hg.place (by unfold block; positivity) (by positivity)
  intro t
  exact (hload t).trans ((add_le_add_left (mul_le_mul_of_nonneg_left (individual_load h C t)
    (by positivity : 0 ≤ 1 + 10 / (order τ : ℚ))) _).trans
      (power_bound ht ht1 (by positivity)))

theorem aux_transfer {δ : Type} [Fintype δ] [DecidableEq δ] {L : δ → ℚ → Prop}
    {a : ι → δ → ℚ} {o : δ} (h : Root X τ S r n) (ht : 0 < τ)
    (ha : Allocation X L a) (ho : ∀ t, L o t) :
    ∃ b, Allocation (intervals X S r ht) L b ∧ ∀ d t,
      (∑ C ∈ (intervals X S r ht).live t, b C d) ≤
        (∑ i ∈ here X S t, a i d) + if d = o then 3*τ else 0 := by
  obtain ⟨V,hV,_,hst⟩ := h.pay ha ho (settled_root X L a o ht _)
  let tag := fun i => V (X.start i) (r i)
  have he (i : ι) (hi : i ∈ S) (t : ℚ) (ha : X.Active i t) :
      tag i = V t (r i) := hst i hi _ _ trivial trivial (X.active_start i) ha
  have hlink (i j : ι) (hl : link X S r i j) : tag i = tag j := by
    obtain ⟨t,hi,hj⟩ := X.meet_iff.mp hl.2.2.2
    rw [he i hl.1 t hi, he j hl.2.1 t hj, hl.2.2.1]
  let b := fun C : Label X S r => tag (member C)
  let Y := intervals X S r ht
  have hb (C : Label X S r) (t : ℚ) (hc : Y.Active C t) : b C = V t (row C) := by
    obtain ⟨i,hi,hat⟩ := (active_iff _ _ _).mp hc
    have hc' := component_linked C.property (member_mem C) hi
    rw [row_eq hi]
    exact (linked_equal hc' hlink).trans (he i (component_of C.property hi).1 t hat)
  have hprice (t : ℚ) :
      Settled X L a o τ (fun u => u = t) S (n t) (V t) := hV t trivial
  refine ⟨b,⟨?_,?_,?_⟩,?_⟩
  · intro C d
    have hc := Y.active_start C
    rw [hb C _ hc]
    exact (hprice _).pos _ (row_open h ht (Y.mem_live.mpr hc)) d
  · intro C
    have hc := Y.active_start C
    rw [hb C _ hc]
    exact (hprice _).total _ (row_open h ht (Y.mem_live.mpr hc))
  · intro C d hne t hc
    rw [hb C t hc] at hne
    exact (hprice t).allowed _ (row_open h ht (Y.mem_live.mpr hc)) d hne _ rfl
  · intro d t
    have hh := cost_le h ht t (w := fun j => V t j d)
      (fun j hj => (hprice t).pos j hj d)
    have heq : ∑ C ∈ Y.live t, b C d = ∑ C ∈ Y.live t, V t (row C) d :=
      sum_congr rfl fun C hC => congrFun (hb C t (Y.mem_live.mp hC)) d
    exact heq.le.trans (hh.trans ((hprice t).paid.load ha rfl d))

theorem aux_total (h : Root X τ S r n) (ht : 0 < τ) (t : ℚ) :
    (intervals X S r ht).load t ≤ (∑ i ∈ here X S t, X.height i) + 3*τ := by
  have ha : Allocation X (fun (_ : Unit) _ => True) (fun i _ => X.height i) := by
    exact ⟨fun i _ => (X.pos i).le,fun i => by simp,fun _ _ _ _ _ => trivial⟩
  obtain ⟨b,hb,hb'⟩ := aux_transfer h ht ha (o := ()) (fun _ => trivial)
  have he (C : Label X S r) : b C () = (intervals X S r ht).height C := by
    simpa using hb.total C
  simpa [he,Instance.load] using hb' () t

end DSA.Box.Auxiliary
