/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveMesh
public import DSA.Envelope
public import DSA.TimeCopy

/-!
# Exact address atoms for the trial and its ranked requests

A common multiple of the finest grid count and all denominators fixes
the mesh once, before considering times, ranks or period choices.
Active ranked requests inherit disjoint sets of atoms from the rational
comparison placement. The width of each set is its envelope height.
-/

@[expose] public section

namespace DSA.Parameters.Trial

open Finset Reserve Time

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ)

def mesh : Mesh D where
  large := T.large
  n := count (base D) (D+1) * ∏ i, (y i).den * (T.envelopes.height i).den
  pos := Nat.mul_pos (count_pos (Address.base_pos T.large) _)
    (prod_pos fun i _ => Nat.mul_pos (y i).den_pos (T.envelopes.height i).den_pos)
  exact_grid := dvd_mul_right _ _

abbrev Atom := (T.mesh y).Atom

def strip (i : ι) := (T.mesh y).segment (y i) (y i + T.envelopes.height i)

theorem exact_den (i : ι) : (y i).den * (T.envelopes.height i).den ∣ (T.mesh y).n :=
  dvd_trans (dvd_prod_of_mem (fun j => (y j).den * (T.envelopes.height j).den) (mem_univ i)) (dvd_mul_left _ _)

theorem strip_interval (i : ι) : interval (T.strip y i) :=
  (T.mesh y).convex_segment _ _

theorem mem_strip {i : ι} {x : T.Atom y} :
    x ∈ T.strip y i ↔ y i ≤ (T.mesh y).point x ∧
      (T.mesh y).point x < y i + T.envelopes.height i := (T.mesh y).mem_segment

/-- At step d the earlier requests are the active ranked requests
originating at depths strictly below d. -/
def previous (d : ℕ) (t : ℚ) (x : T.Atom y) : Prop :=
  ∃ q ∈ T.rankedAt T.root t, q.depth < d ∧ x ∈ T.strip y q.label

def region (d : ℕ) (P : Finset ℚ) : Row (T.Atom y) :=
  (T.mesh y).row (fun x => ∃ t ∈ P, T.previous y d t x)

variable {T y} {i j : ι} {t : ℚ} {q r : Ranked ι} {d : ℕ}

theorem Witness.width (h : T.Witness y) (i : ι) :
    Demand.width (T.mesh y).mass (T.strip y i) = T.envelopes.height i := by
  have hl := (T.mesh y).exact_of_den (h.bottom i)
    ((dvd_mul_right _ _).trans (T.exact_den y i))
  have hh := (T.mesh y).exact_of_den (T.envelopes.pos i).le
    ((dvd_mul_left _ _).trans (T.exact_den y i))
  rw [strip,(T.mesh y).segment_width hl ((T.mesh y).exact_add hl hh)
    (le_add_of_nonneg_right (T.envelopes.pos i).le) (h.top i)]
  ring

theorem Witness.size_le (h : T.Witness y) (i : ι) :
    T.rounded.height i ≤ Demand.width (T.mesh y).mass (T.strip y i) := by
  rw [h.width]
  exact le_mul_of_one_le_left (T.rounded.pos i).le (enlargement_ge D)

theorem Witness.apart (h : T.Witness y) (hne : i ≠ j) (hi : X.Active i t)
    (hj : X.Active j t) : Disjoint (T.strip y i) (T.strip y j) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hl,hr⟩ := (T.mem_strip y).mp hx
  obtain ⟨hl',hr'⟩ := (T.mem_strip y).mp hy
  exact (h.sep _ _ hne (X.meet_of_active hi hj)).elim
    (fun h => hr.not_ge (h.trans hl')) (fun h => hr'.not_ge (h.trans hl))

theorem Witness.ranked_apart (h : T.Witness y) (hq : q ∈ T.rankedAt T.root t)
    (hr : r ∈ T.rankedAt T.root t) (hne : q ≠ r) :
    Disjoint (T.strip y q.label) (T.strip y r.label) := by
  classical
  apply h.apart _ (ranked_label hq).2 (ranked_label hr).2
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  intro he
  exact hne ((Ranked.mem_family.mp hq).unique (Ranked.mem_family.mp hr)
    T.root_starts hq' hr' he)

theorem Witness.avoids_previous (h : T.Witness y) (hq : q ∈ T.rankedAt T.root t)
    (he : d ≤ q.depth) {x : T.Atom y} (hx : x ∈ T.strip y q.label) :
    ¬ T.previous y d t x := by
  rintro ⟨r,hr,hd,hy⟩
  have hne : q ≠ r := fun eq => (he.trans_eq (congrArg Ranked.depth eq)).not_gt hd
  exact disjoint_left.mp (h.ranked_apart hq hr hne) hx hy

theorem Witness.free_atom (h : T.Witness y) (hq : q ∈ T.rankedAt T.root t)
    {x : T.Atom y} (hx : x ∈ T.strip y q.label) (j : Fin (D+2)) :
    T.FreePoint y t ((T.mesh y).atLevel j x) :=
  h.free_home hq ((T.mesh y).inside j x).1 ((T.mesh y).inside j x).2
    ((T.mem_strip y).mp hx).1 ((T.mem_strip y).mp hx).2

/-- On an actual time-tree copy the earlier envelopes can equivalently
be tested using the original labels retained by the copy. -/
theorem previous_iff {V : Node ι}
    (hv : V ∈ level T.envelopes (markSize D) (error D) T.root d) (ht : t ∈ V.times)
    (x : T.Atom y) :
    T.previous y d t x ↔ ∃ i ∈ earlier T.envelopes (markSize D) (error D) T.root
      (stages D) d V, T.envelopes.Active i t ∧ x ∈ T.strip y i := by
  classical
  constructor
  · rintro ⟨q,hq,hd,hx⟩
    obtain ⟨hf,ha⟩ := mem_filter.mp hq
    obtain ⟨hi,ha'⟩ := (mem_earlier hv ht).mpr ⟨q,hf,hd,rfl,ha⟩
    exact ⟨_,hi,ha',hx⟩
  · rintro ⟨i,hi,ha,hx⟩
    obtain ⟨q,hf,hd,rfl,htq⟩ := (mem_earlier hv ht).mp ⟨hi,ha⟩
    exact ⟨q,mem_filter.mpr ⟨hf,htq⟩,hd,hx⟩

end DSA.Parameters.Trial
