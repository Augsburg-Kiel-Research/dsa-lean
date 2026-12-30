/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ProjectAssign

@[expose] public section

namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

/-! The nominal instance retains all nontiny requests and adds
the boxes. Its demand at one destination is bounded by the original
gain at that destination plus a single compression and rounding error. -/

open Box.Availability
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Instance ι} {p : Params}
  {y : ι → ℝ} {H : ℝ} {P : Partition X p y} {Q : Frame X p y H}
  {k : ℕ} {e : Entry ι} {i : ι} {t : ℚ}
variable {γ : Type} [Fintype γ] {Y : Instance γ} {M : Menu P Q}

abbrev Objects (X : Instance ι) (p : Params) (γ : Type) := ↥(rest X p) ⊕ γ

def objects (X : Instance ι) (p : Params) (Y : Instance γ) : Instance (Objects X p γ) :=
  Box.combine (Box.Ordinary.restrictTo X (rest X p)) Y

omit [DecidableEq ι] in
theorem split_mass (p : Params) (X : Instance ι) (w : ι → ℚ) (t : ℚ) :
    (∑ i ∈ Box.here X (rest X p) t, w i) + (∑ i ∈ Box.here X (tiny X p) t, w i) =
      mass X w t := by
  rw [Box.here,Box.here,sum_filter,sum_filter,add_comm,tiny,rest,
    sum_filter_add_sum_filter_not,mass,Instance.live,sum_filter]

namespace Route
variable (r : Route M Y)

def place : Objects X p γ → Place ι := Sum.elim (fun i => r.a i.val) r.b

def demand (d : Place ι) (t : ℚ) :=
  load (objects X p Y) (fun j => if r.place j = d then (objects X p Y).height j else 0) t

theorem used {j : Objects X p γ} (hj : (objects X p Y).Active j t)
    (he : r.place j = some e) : e ∈ M.entries (P.part t) ∧ e.Busy X t := by
  rcases j with i|b
  · have hh := r.chosen (mem_rest.mp i.property) he
    exact ⟨hh.2 _ hj,i,hj,hh.1.symm ▸ X.pos i⟩
  have hh := r.packed he _ hj
  exact ⟨(mem_filter.mp hh.1).1,hh.2.2⟩

theorem demand_le (d : Place ι) (l : Label p) (t : ℚ) (w : ι → ℚ)
    (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, p.h < X.height i → X.Active i t → r.a i = d → X.height i ≤ w i)
    (hb : ∀ b, Y.Active b t → r.b b = d → r.l b = l)
    (hs : ∀ i, X.height i ≤ p.h → X.Active i t → M.share i l = w i) :
    r.demand d t ≤ mass X w t + p.error := by
  have hr : r.demand d t =
      (∑ i ∈ Box.here X (rest X p) t, if r.a i = d then X.height i else 0) +
      load Y (fun b => if r.b b = d then Y.height b else 0) t := by
    rw [demand,objects,Box.combine_load,← Box.Ordinary.restrict_load X (rest X p)
      (fun i => if r.a i = d then X.height i else 0)]
    rfl
  have h1 : (∑ i ∈ Box.here X (rest X p) t, if r.a i = d then X.height i else 0) ≤
      ∑ i ∈ Box.here X (rest X p) t, w i := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    split
    next h => exact ha i (mem_rest.mp hi) ht h
    exact hw i
  have h2 : load Y (fun b => if r.b b = d then Y.height b else 0) t ≤
      load Y (fun b => if r.l b = l then Y.height b else 0) t := by
    refine sum_le_sum fun b _ => ?_
    by_cases h : Y.Active b t
    · simp only [h,↓reduceIte]
      split
      next he => rw [ite_eq_left (hb _ h he)]
      split
      · exact (Y.pos _).le
      exact le_rfl
    simp [h]
  have h3 : (∑ i ∈ Box.here X (tiny X p) t, M.share i l) =
      ∑ i ∈ Box.here X (tiny X p) t, w i :=
    sum_congr rfl fun _ hi => hs _ (mem_tiny.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  rw [hr,← split_mass p X w t,add_assoc]
  apply add_le_add h1
  exact (h2.trans (r.bound _ _)).trans (by rw [h3])

theorem room_demand (he : e ∈ rooms (M.entries (P.part t))) :
    r.demand (some e) t ≤ mass X e.gain t + p.error := by
  apply r.demand_le _ (M.label (P.part t) e) _ _
    (((M.plan _).good e (mem_filter.mp he).1).nonneg)
  · exact fun _ hi _ ha => (r.chosen hi ha).1.ge
  · exact fun _ ht hb => (r.packed hb _ ht).2.1.symm
  exact fun _ _ ht => M.share_live ht he

theorem spill_demand (t : ℚ) : r.demand none t ≤ 3*p.b + Q.cost + p.error := by
  let w (i) := X.height i - served (M.entries (P.part t)) i
  have hh : mass X w t ≤ 3*p.b + Q.cost := by
    unfold w mass
    rw [sum_sub_distrib]
    exact sub_le_iff_le_add.mpr (M.charge t)
  refine le_trans (r.demand_le _ none _ w
    (fun i => sub_nonneg.mpr (M.served_le _ _)) ?_
    (fun _ _ h => r.spilled h) (fun _ hs ht => M.overflow_share hs ht)) (add_le_add_left hh _)
  intro i hi ht h
  unfold w
  rw [(r.missed hi h).2 _ ht,sub_zero]

theorem spill_height {j : Objects X p γ} (hj : r.place j = none) :
    (objects X p Y).height j ≤ p.η := by
  rcases j with i|b
  · exact (r.missed (mem_rest.mp i.property) hj).1
  exact (r.height b).trans_le (p.Bτ.trans p.τη)

end Route

end
end DSA.Project
