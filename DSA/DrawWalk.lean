/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitPaths
public import DSA.ReserveTestPartition

@[expose] public section

/-!
# Where a draw can still matter

An earlier draw can affect a test only if every intermediate unit
continues in some row. The count takes the union over all possible
rows before descending to the next copy.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve Variation
open scoped Classical

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {r : RowId D} {d s k : ℕ}
    {V W : Node ι} {u w : ℤ}

theorem count_union {A B : Type} [DecidableEq B] {U : Finset A} {f : A → Finset B}
    {S a b : ℕ} (h : U.card ≤ S^a) (hf : ∀ i ∈ U, (f i).card ≤ S^b) :
    (U.biUnion f).card ≤ S^(a+b) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum hf).trans
  rw [sum_const,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ h

noncomputable def continuingUnits (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (V : Node ι) :=
  (T.units d V).filter fun u => ∃ t ∈ T.onUnit d V u, ∃ r, ¬T.stopsHere y t r d

theorem continuing_count (y : ι → ℚ) (hv : V ∈ T.copies d) :
    (T.continuingUnits y d V).card ≤ (base D)^132 := by
  have hd := T.large
  have hb := base_large hd
  by_cases hn : V.times.Nonempty
  · let P := T.testPartition y hv hn
    have hu : T.continuingUnits y d V ⊆ P.marked := by
      intro u hu
      obtain ⟨_,t,ht,r,hr⟩ := mem_filter.mp hu
      obtain ⟨ht,he⟩ := onUnit_mem.mp ht
      obtain ⟨j,hj,rfl⟩ := Node.time_surj hn ht
      rw [← he,← T.testPartition_coord y hv hn j]
      exact by_contra fun hc => hr (T.testPartition_stop y hv hn hj hc r)
    apply (card_le_card hu).trans
    exact (T.occupiedCopy y hv hn).possible (fun x => ((T.mesh y).mass_pos x).le)
      (T.mesh y).total.le P.coord (by omega) (by omega) P.marked (fun _ hm => (mem_filter.mp hm).2.le)
  · simp [continuingUnits,units,not_nonempty_iff_eq_empty.mp hn]

abbrev Place (ι : Type) := Node ι × ℤ

def ValidPlace (T : Trial X D H) (d : ℕ) (p : Place ι) : Prop :=
  p.1 ∈ T.copies d ∧ p.2 ∈ T.units d p.1

noncomputable def here (T : Trial X D H) (t : ℚ) (d : ℕ) : Place ι :=
  (T.copyAt d t,T.position d t)

theorem here_valid (ht : T.hasCopy d t) : T.ValidPlace d (T.here t d) := by
  obtain ⟨V,hv,ht⟩ := ht
  simp only [ValidPlace,here,copyAt_eq hv ht]
  exact ⟨hv,mem_image_of_mem _ ht⟩

noncomputable def follow (T : Trial X D H) (y : ι → ℚ) (d : ℕ) (p : Place ι) :=
  (T.offspring d p.1 p.2).biUnion fun W =>
    (T.continuingUnits y (d+1) W).image fun w => (W,w)

theorem offspring_small (hv : V ∈ T.copies d) (hu : u ∈ T.units d V) :
    (T.offspring d V u).card ≤ (base D)^2 := by
  apply (offspring_count hv hu).trans
  have hb := base_large T.large
  have hd := T.large
  nlinarith

theorem follow_count (y : ι → ℚ) {p : Place ι} (hp : T.ValidPlace d p) :
    (T.follow y d p).card ≤ (base D)^134 :=
  count_union (offspring_small hp.1 hp.2) (fun _ hw =>
    card_image_le.trans (continuing_count y (mem_filter.mp hw).1))

theorem enter_child (hh : T.hasCopy (d+1) t) :
    T.copyAt (d+1) t ∈ T.offspring d (T.copyAt d t) (T.position d t) := by
  exact mem_filter.mpr ⟨(here_valid hh).1,t,T.in_copy _ _,
    onUnit_mem.mpr ⟨T.in_copy _ _,rfl⟩⟩

theorem follow_mem (hh : T.hasCopy (d+1) t) (hc : ¬T.stopsHere y t r (d+1)) :
    T.here t (d+1) ∈ T.follow y d (T.here t d) :=
  mem_biUnion.mpr ⟨_,enter_child hh,mem_image.mpr ⟨_,mem_filter.mpr ⟨(here_valid hh).2,t,
    onUnit_mem.mpr ⟨T.in_copy _ _,rfl⟩,r,hc⟩,rfl⟩⟩

noncomputable def walk (T : Trial X D H) (y : ι → ℚ) (s : ℕ) (p : Place ι) :
    ℕ → Finset (Place ι)
  | 0 => {p}
  | k+1 => (T.walk y s p k).biUnion (T.follow y (s+k))

theorem walk_valid {p a : Place ι} (hp : T.ValidPlace s p)
    (ha : a ∈ T.walk y s p k) : T.ValidPlace (s+k) a := by
  cases k with
  | zero =>
    rw [walk,mem_singleton] at ha
    exact ha ▸ hp
  | succ k =>
    rw [walk] at ha
    obtain ⟨_,_,hh⟩ := mem_biUnion.mp ha
    obtain ⟨W,hw,hh⟩ := mem_biUnion.mp hh
    obtain ⟨w,hu,rfl⟩ := mem_image.mp hh
    exact ⟨(mem_filter.mp hw).1,(mem_filter.mp hu).1⟩

theorem walk_count (y : ι → ℚ) {p : Place ι} (hp : T.ValidPlace s p) (k : ℕ) :
    (T.walk y s p k).card ≤ (base D)^(134*k) := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,Nat.mul_succ]
    exact count_union ih fun _ ha => follow_count y (walk_valid hp ha)

theorem walk_mem (ht : T.hasCopy d t) (hs : T.lastDraw y t r d = s) :
    T.here t d ∈ T.walk y s (T.here t s) (d-s) := by
  have hsd := T.lastDraw_le y t r d
  rw [hs] at hsd
  obtain ⟨V,hv,ht⟩ := ht
  suffices hh : ∀ k, s+k ≤ d → T.here t (s+k) ∈ T.walk y s (T.here t s) k by
    simpa [Nat.add_sub_of_le hsd] using hh (d-s) (by omega)
  intro k
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    intro hk
    rw [walk]
    exact mem_biUnion.mpr ⟨_,ih (by omega),follow_mem
      ⟨_,earlier_copy hv ht hk,T.in_copy _ _⟩ (continued (r := r) (by omega) hk)⟩

end DSA.Parameters.Trial
