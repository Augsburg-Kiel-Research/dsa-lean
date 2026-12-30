/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinCentral

@[expose] public section

/-!
# Grouping by cumulative address

Compute the preliminary stack in start order. Bucket a request by
the width-w cell containing its bottom, separating a tall request
from the short requests in the same cell. No short request can be
delayed by more than 2w, and a tall request has no later neighbor
in its bucket. Consequently, before the central slot the active
stack lies below the active mass plus 2w.
-/

namespace DSA.Join.Pivot
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [Naming ι] {X : Instance ι} {t x w B : ℚ}

noncomputable def old (X : Instance ι) (t : ℚ) := position X t X.start

noncomputable def bucket (X : Instance ι) (t w : ℚ) (i : ι) : ℕ :=
  2*⌊old X t i/w⌋₊ + if w < X.height i then 1 else 0

def count (X : Instance ι) (w : ℚ) := 2*(⌊X.peak/w⌋₊+1)

theorem bucket_bound (hw : 0 < w) (i) (hi : i ∈ X.live t) :
    bucket X t w i ∈ range (count X w) := by
  have hh : old X t i + X.height i ≤ X.peak :=
    (stack (rank_inj X X.start) le_rfl t).top i hi
  have hl := (le_add_of_nonneg_right (X.pos i).le).trans hh
  have hf := Nat.floor_mono (div_le_div_of_nonneg_right hl hw.le)
  rw [mem_range,bucket,count]
  split <;> omega

theorem short_shift (hw : 0 < w) {i j : ι}
    (hh : old X t i + X.height i ≤ old X t j)
    (he : bucket X t w j ≤ bucket X t w i) :
    old X t j + X.height j ≤ old X t i + X.height i + 2*w := by
  have hx : 0 ≤ old X t i := mass_nonneg _ _
  have hi := X.pos i
  have hj : 0 ≤ old X t j := by linarith
  have hl := Nat.floor_mono (div_le_div_of_nonneg_right
    (show old X t i ≤ old X t j by linarith) hw.le)
  have hg : ⌊old X t j/w⌋₊ = ⌊old X t i/w⌋₊ := by
    unfold bucket at he
    split at he <;> split at he <;> omega
  have ht := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (old X t j / w))
  rw [hg] at ht
  have hu := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hx hw.le))
  have hs : ¬w < X.height i := by linarith
  rw [bucket,bucket,ite_eq_right hs,hg] at he
  by_cases h : w < X.height j
  · rw [ite_eq_left h] at he
    omega
  · linarith

theorem prior (hw : 0 < w) {i j : ι} (hi : i ∈ X.live t) (hj : j ∈ X.live t)
    (he : bucket X t w j ≤ bucket X t w i) :
    old X t j + X.height j ≤ old X t i + X.height i + 2*w := by
  by_cases h : i = j
  · subst j; linarith
  rcases (stack (rank_inj X X.start) le_rfl t).sep _ hi _ hj h with hh|hh
  · exact short_shift hw hh he
  · change old X t j + X.height j ≤ old X t i at hh
    linarith [X.pos i]

theorem delay (hw : 0 < w) {i : ι} (hi : i ∈ X.live t) :
    position X t (bucket X t w) i + X.height i ≤ old X t i + X.height i + 2*w := by
  let k := rank X (bucket X t w)
  let A := through (X.live t) k i
  have hh : A.Nonempty := ⟨i,mem_filter.mpr ⟨hi,le_rfl⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image A (rank X X.start) hh
  have hs : A ⊆ through (X.live t) (rank X X.start) j :=
    fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,hmax u hu⟩
  obtain ⟨hm,he⟩ := mem_filter.mp hj
  apply le_trans _ (prior hw hi hm (rank_tag he))
  unfold position old
  rw [top_eq (rank_inj _ _) hi,position,top_eq (rank_inj _ _) hm]
  exact mass_mono _ hs

theorem left_prefix (hx : x ≤ t) {i : ι} (hi : i ∈ present X (X.live t) x) :
    old X t i + X.height i ≤ mass X (present X (X.live t) x) := by
  obtain ⟨hm,ha⟩ := mem_filter.mp hi
  rw [old,position,top_eq (rank_inj _ _) hm]
  apply mass_mono
  intro j hj
  obtain ⟨hu,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hu,(rank_tag he).trans ha.1,hx.trans_lt (X.mem_live.mp hu).2⟩

theorem bucket_prefix (hw : 0 < w) (hx : x ≤ t) {i : ι}
    (hi : i ∈ present X (X.live t) x) :
    position X t (bucket X t w) i + X.height i ≤ mass X (present X (X.live t) x) + 2*w :=
  (delay hw (mem_filter.mp hi).1).trans (add_le_add_left (left_prefix hx hi) _)

theorem left_cover (X : Instance ι) (hb : 0 < B) (hw : 0 < w) (hx : x ≤ t) :
    Cover X (position X t (bucket X t w)) (present X (X.live t) x) B (2*w+2*B) := by
  have hn := mass_nonneg X (present X (X.live t) x)
  apply cover_band (l := 0) (u := mass X (present X (X.live t) x)+2*w) hb le_rfl
    (by linarith) _ (by simp)
  exact fun i hi => ⟨mass_nonneg _ _,bucket_prefix hw hx hi⟩

end DSA.Join.Pivot
