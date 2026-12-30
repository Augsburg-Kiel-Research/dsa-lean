/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatAll

@[expose] public section

/-!
# Geometric compatibility after restoration

Index the overflow, cells and explicit reservations by a common finite type.
The self-compatible indices can serve multiple requests. For an explicit
reservation, its index is incompatible with itself. We prove that two
simultaneously active requests cannot both use it, even when they trace
back to the same virtual copy.
-/

namespace DSA.Sweep.Seats.System

open Finset DSA.Time

variable {ι δ : Type} (T : System ι δ) (p : ℕ) (g : Ranked ι → δ)
  (legal : ℚ → δ → Prop) (ok : δ → δ → Prop)

/-- The only requirements on the geometry for the restoration argument.
Eligibility depends on height and location. A destination of one tiny
request is shared and eligible for every other tiny request. -/
structure Geometry : Prop where
  eligible : ∀ q ∈ Ranked.family T.X T.α T.a T.R (p+1), legal (T.X.height q.label) (g q)
  compatible : ∀ t ∈ T.R.times, ∀ q ∈ T.current p t, ∀ r ∈ T.current p t, q ≠ r → ok (g q) (g r)
  tiny : ∀ h j, 0 < h → h ≤ T.h₀ → legal h j →
    ok j j ∧ ∀ x, 0 < x → x ≤ T.h₀ → legal x j
  overflow : ∀ i ∈ T.R.jobs, legal (T.X.height i) T.o
  free_left : ∀ j, ok T.o j
  free_right : ∀ j, ok j T.o

variable [Fintype δ] [DecidableEq δ]

/-- The properties of the fractional placement immediately before box
compression. The only possible extra cost at a slot is charged to overflow. -/
structure Restored (z : ι → δ → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ z i j
  total : ∀ i, ∑ j, z i j = T.X.height i
  single : ∀ i, T.h₀ < T.X.height i → ∃ j, ∀ k, z i k = if j = k then T.X.height i else 0
  eligible : ∀ i ∈ T.R.jobs, ∀ j, 0 < z i j → legal (T.X.height i) j
  compatible : ∀ t ∈ T.R.times,
    ∀ i ∈ active T.X T.R.jobs t, ∀ k ∈ active T.X T.R.jobs t, i ≠ k →
    ∀ j l, 0 < z i j → 0 < z k l → ok j l
  trace : ∀ i ∈ T.R.jobs, ∀ j, 0 < z i j → j ≠ T.o → ∀ t ∈ T.R.times, T.X.Active i t →
    ∃ q ∈ T.current p t, g q = j
  budget : ∀ t ∈ T.R.times, ∀ j,
    ∑ i ∈ active T.X T.R.jobs t, z i j ≤
      (∑ q ∈ T.current p t, if g q = j then T.X.height q.label else 0) +
      (if T.o = j then ((T.H.card:ℚ)+1)*T.F + p*T.a else 0)

variable {T p g legal ok} {t : ℚ} {q : Ranked ι} {i k : ι} {j l : δ}

theorem Geometry.final_legal (h : T.Geometry p g legal ok)
    (hg : T.Matches p g) (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1)
    (hi : i ∈ T.R.jobs) (hj : 0 < T.finalAmount g i j) :
    legal (T.X.height i) j := by
  by_cases hn : j = T.o
  · exact hn.symm ▸ h.overflow i hi
  obtain ⟨q,hv,_,rfl,hh⟩ := final_origin hg hα cap hi hn hj
  have he := h.eligible q (Ranked.mem_family.mpr hv)
  rcases hh with hh | ⟨hq,hi⟩
  · exact hh ▸ he
  · exact (h.tiny _ _ (T.X.pos _) hq he).2 _ (T.X.pos _) hi

/-- Two users of one private reservation would exceed the single active
comparison height there. -/
theorem Geometry.exclusive (h : T.Geometry p g legal ok) (hg : T.Matches p g)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) (ht : t ∈ T.R.times)
    (hi : i ∈ active T.X T.R.jobs t) (hk : k ∈ active T.X T.R.jobs t) (hne : i ≠ k)
    (hj : 0 < T.finalAmount g i j) (hl : 0 < T.finalAmount g k j)
    (hq : q ∈ T.current p t) (he : g q = j)
    (hh : T.X.height q.label = T.X.height i ∨
      T.X.height q.label ≤ T.h₀ ∧ T.X.height i ≤ T.h₀) : ok j j := by
  classical
  subst j
  by_contra hn
  have hno : T.o ≠ g q := fun he => hn (he ▸ h.free_left (g q))
  have hbig : T.h₀ < T.X.height q.label := by
    refine lt_of_not_ge (fun hq' => hn ?_)
    exact (h.tiny _ _ (T.X.pos _) hq' (h.eligible _ (mem_filter.mp hq).1)).1
  have heq : T.X.height q.label = T.X.height i := hh.resolve_right (fun hs => hbig.not_ge hs.1)
  have he : T.finalAmount g i (g q) = T.X.height q.label := by
    obtain ⟨j,hj'⟩ := T.final_single g (show T.h₀ < T.X.height i from heq ▸ hbig)
    rw [hj' (g q)] at hj ⊢
    split
    · exact heq.symm
    · rename_i hne
      rw [ite_eq_right hne] at hj
      exact (lt_irrefl _ hj).elim
  have hb := final_budget (T.current_iff p t) hg hα cap ht (g q)
  rw [ite_eq_right hno, add_zero, sum_eq_single_of_mem q hq, ite_eq_left rfl] at hb
  · have hs : {i,k} ⊆ active T.X T.R.jobs t :=
      insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hk⟩
    have hsum := sum_le_sum_of_subset_of_nonneg (f := fun a => T.finalAmount g a (g q))
      hs (fun a _ _ => T.final_nonneg g a (g q))
    rw [sum_pair hne,he] at hsum
    exact (not_lt_of_ge (hsum.trans hb)) (lt_add_of_pos_right _ hl)
  · intro r hr hrq
    exact ite_eq_right (fun (er : g r = g q) => hn (er ▸ h.compatible t ht r hr q hq hrq))

theorem Geometry.final_compatible (h : T.Geometry p g legal ok) (hg : T.Matches p g)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) (ht : t ∈ T.R.times)
    (hi : i ∈ active T.X T.R.jobs t) (hk : k ∈ active T.X T.R.jobs t) (hne : i ≠ k)
    (hj : 0 < T.finalAmount g i j) (hl : 0 < T.finalAmount g k l) : ok j l := by
  by_cases hj' : j = T.o
  · exact hj'.symm ▸ h.free_left _
  by_cases hl' : l = T.o
  · exact hl'.symm ▸ h.free_right _
  obtain ⟨q,hv,htq,rfl,hh⟩ := final_origin hg hα cap (mem_filter.mp hi).1 hj' hj
  obtain ⟨r,hw,htr,rfl,_⟩ := final_origin hg hα cap (mem_filter.mp hk).1 hl' hl
  have hq := (T.current_iff p t _).mpr ⟨hv,htq _ ht (mem_filter.mp hi).2⟩
  have hr := (T.current_iff p t _).mpr ⟨hw,htr _ ht (mem_filter.mp hk).2⟩
  rcases eq_or_ne q r with rfl | hn
  · exact h.exclusive hg hα cap ht hi hk hne hj hl hq rfl hh
  · exact h.compatible _ ht _ hq _ hr hn

theorem Geometry.restore_matching (h : T.Geometry p g legal ok) (hg : T.Matches p g)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) :
    T.Restored p g legal ok (T.finalAmount g) where
  nonneg := T.final_nonneg g
  total := T.final_total g
  single _ := T.final_single g
  eligible _ hi _ hj := h.final_legal hg hα cap hi hj
  compatible _ ht _ hi _ hk hne _ _ hj hl := h.final_compatible hg hα cap ht hi hk hne hj hl
  trace i hi j hj hn t ht ha := by
    obtain ⟨q,hv,hq,he,_⟩ := final_origin hg hα cap hi hn hj
    exact ⟨q,(T.current_iff p t q).mpr ⟨hv,hq _ ht ha⟩,he⟩
  budget t ht j := final_budget (T.current_iff p t) hg hα cap ht j

/-- Each child uniquely determines its parent, hence the tree can
read its virtual placements directly from the comparison. -/
noncomputable def withPlacement (T : System ι δ) (g : Ranked ι → δ) : System ι δ := by
  classical
  exact { T with virtual := fun d V i =>
    if h : ∃ U, T.atLevel d U ∧ T.Child U V then g ⟨i,d,h.choose,some V⟩ else T.o }

omit [Fintype δ] [DecidableEq δ] in
theorem withPlacement_matches (T : System ι δ) (g : Ranked ι → δ) (p : ℕ) :
    (T.withPlacement g).Matches p g := by
  classical
  intro i d U V hv
  have hh : ∃ P, T.atLevel d P ∧ T.Child P V := ⟨U,hv.2.1.node,hv.2.2.2.2.1⟩
  have he : hh.choose = U :=
    parent_unique hh.choose_spec.1 hv.2.1.node hh.choose_spec.2 hv.2.2.2.2.1
  simp [withPlacement,hh,he]

/-- Restoration of long requests for the marked time tree, with p+1
levels. No choice of intermediate reserves or seat assignments is
required as input. -/
theorem Geometry.restore (h : T.Geometry p g legal ok)
    (hα : T.α = 1/((p+1:ℕ):ℚ)) (cap : ∀ t, load T.X T.R.jobs t ≤ 1) :
    ∃ z, T.Restored p g legal ok z := by
  let V := T.withPlacement g
  have hv : V.Geometry p g legal ok :=
    ⟨h.eligible,h.compatible,h.tiny,h.overflow,h.free_left,h.free_right⟩
  have hz := hv.restore_matching (T.withPlacement_matches g p) hα cap
  exact ⟨_,hz.nonneg,hz.total,hz.single,hz.eligible,hz.compatible,hz.trace,hz.budget⟩

end DSA.Sweep.Seats.System
