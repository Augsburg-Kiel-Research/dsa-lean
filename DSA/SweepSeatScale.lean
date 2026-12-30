/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepSeatGeometry
public import DSA.Normalize

@[expose] public section

/-!
# Restoration on the trial's marked envelope tree

The tree sees enlarged heights. The sweep sees nominal heights. We carry
out restoration with enlarged units for every height, threshold and
capacity, then divide the entire allocation by the enlargement factor.
The extra charge is at most 5/(2D) even before this division.
-/

namespace DSA.Parameters.Trial
open Finset DSA.Time DSA.Sweep.Seats

variable {ι δ : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (R : Node ι)

def markSize (D : ℕ) : ℚ := 1 / stages D

theorem stages_pos (hD : 1024 ≤ D) : 0 < stages D := by
  have hd : 0 < D := by omega
  unfold stages
  positivity

theorem markSize_pos (hD : 1024 ≤ D) : 0 < markSize D :=
  one_div_pos.mpr (by exact_mod_cast stages_pos hD)

theorem enlarge_pos (D : ℕ) : 0 < enlargement D := zero_lt_one.trans_le (enlargement_ge D)

theorem restoration_error (hD : 1024 ≤ D) {n : ℕ} (hn : n+1 ≤ D^5) :
    ((n:ℚ)+1)*(2*markSize D) + ((stages D-1:ℕ):ℚ)*error D ≤ 5/(2*D:ℚ) := by
  have hd : 0 < D := by omega
  have hd' : (0 : ℚ) < D := by exact_mod_cast hd
  have hs : (0 : ℚ) < stages D := by exact_mod_cast stages_pos hD
  have h₁ : ((n:ℚ)+1)*(2*markSize D) ≤ 2/D := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (n:ℚ)+1 ≤ (D:ℚ)^5 by exact_mod_cast hn)
      (mul_nonneg (by norm_num) (markSize_pos hD).le)) ?_
    unfold markSize stages
    push_cast
    exact le_of_eq (by field_simp)
  have he : 2*D*stages D ≤ base D := by
    have d : D ≤ stages D := Nat.le_self_pow (by decide : 6 ≠ 0) D
    have s := stages_pos hD
    rw [base, mul_assoc]
    exact Nat.mul_le_mul (by decide : 2 ≤ 10^6) ((Nat.mul_le_mul_right _ d).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right s (by decide : 2 ≤ 6)))
  have hb : (0 : ℚ) < base D := by exact_mod_cast (show 0 < base D by have := base_large hD; omega)
  have h₂ : ((stages D-1:ℕ):ℚ)*error D ≤ 1/(2*D:ℚ) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show ((stages D-1:ℕ):ℚ) ≤ stages D by exact_mod_cast Nat.sub_le _ 1)
      (error_pos hD).le) ?_
    rw [error,← mul_div_assoc,div_le_div_iff₀ hb (by positivity),mul_one,one_mul,mul_comm]
    exact_mod_cast he
  refine (add_le_add h₁ h₂).trans ?_
  exact le_of_eq (by field_simp; ring)

/-- Flexibles active at a slot of the comparison. -/
noncomputable def rankedAt (t : ℚ) : Finset (Ranked ι) := by
  classical
  exact (Ranked.family T.envelopes (markSize D) (error D) R (stages D)).filter
    fun q => Ranked.Active T.envelopes q t

theorem envelope_limit (t : ℚ) : load T.envelopes R.jobs t ≤ 1 := by
  apply le_trans _ ((T.envelopes.load_le_peak t).trans T.peak_le)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact T.envelopes.mem_live.mpr (mem_filter.mp hi).2
  · exact fun i _ _ => (T.envelopes.pos i).le

variable (starts : ∀ i ∈ R.jobs, X.start i ∈ R.times) (o : δ)

/-- The marked tree for these flexible requests. Virtual placements
are read from the given ranked comparison by Geometry.restore. -/
def seatTree (starts : ∀ i ∈ R.jobs, X.start i ∈ R.times) (o : δ) : System ι δ where
  X := T.envelopes
  R := R
  α := markSize D
  a := error D
  h₀ := enlargement D * tiny D
  H := T.heights.image (fun h => enlargement D * h)
  o := o
  virtual := fun _ _ _ => o
  threshold := markSize_pos T.large
  variation := error_pos T.large
  positive := by
    intro h hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mul_pos (enlarge_pos D) (T.rounded.pos i)
  starts := starts
  heights := by
    intro i _ hi
    have hh : tiny D < T.rounded.height i := (mul_lt_mul_iff_right₀ (enlarge_pos D)).mp hi
    exact mem_image.mpr ⟨_,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩,rfl⟩

theorem rank_eq (t : ℚ) : (T.seatTree R starts o).current (stages D-1) t = T.rankedAt R t := by
  unfold System.current
  rw [Nat.sub_add_cancel (stages_pos T.large)]
  rfl

theorem cost_bound :
    (((T.seatTree R starts o).H.card:ℚ)+1)*(T.seatTree R starts o).F +
      ((stages D-1:ℕ):ℚ)*error D ≤ 5/(2*D:ℚ) :=
  restoration_error T.large ((Nat.succ_le_succ card_image_le).trans T.classes_bound)

variable (g : Ranked ι → δ) (legal : ℚ → δ → Prop) (ok : δ → δ → Prop)

/-- Geometric and height restrictions in nominal units. -/
structure RankedPlacement (o : δ) : Prop where
  eligible : ∀ q ∈ Ranked.family T.envelopes (markSize D) (error D) R (stages D),
    legal (T.rounded.height q.label) (g q)
  compatible : ∀ t ∈ R.times, ∀ q ∈ T.rankedAt R t, ∀ r ∈ T.rankedAt R t, q ≠ r → ok (g q) (g r)
  tiny_shared : ∀ h j, 0 < h → h ≤ tiny D → legal h j →
    ok j j ∧ ∀ x, 0 < x → x ≤ tiny D → legal x j
  overflow : ∀ i ∈ R.jobs, legal (T.rounded.height i) o
  free_left : ∀ j, ok o j
  free_right : ∀ j, ok j o

variable [Fintype δ] [DecidableEq δ]

/-- Comparison on the original labels. Large requests are outside
the root job set. Each nonoverflow location still has an active
comparison occupant, so remains compatible with those large requests. -/
structure NominalPlacement (o : δ) (z : ι → δ → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ z i j
  total : ∀ i, ∑ j, z i j = T.rounded.height i
  single : ∀ i, tiny D < T.rounded.height i →
    ∃ j, ∀ k, z i k = if j = k then T.rounded.height i else 0
  eligible : ∀ i ∈ R.jobs, ∀ j, 0 < z i j → legal (T.rounded.height i) j
  compatible : ∀ t ∈ R.times,
    ∀ i ∈ active T.rounded R.jobs t, ∀ k ∈ active T.rounded R.jobs t, i ≠ k →
    ∀ j l, 0 < z i j → 0 < z k l → ok j l
  trace : ∀ i ∈ R.jobs, ∀ j, 0 < z i j → j ≠ o → ∀ t ∈ R.times, T.rounded.Active i t →
    ∃ q ∈ T.rankedAt R t, g q = j
  budget : ∀ t ∈ R.times, ∀ j,
    ∑ i ∈ active T.rounded R.jobs t, z i j ≤
      (∑ q ∈ T.rankedAt R t, if g q = j then T.rounded.height q.label else 0) +
      (if o = j then 5/(2*D:ℚ) else 0)

variable {T R o g legal ok} {z : ι → δ → ℚ}

omit [Fintype δ] [DecidableEq δ] in
theorem RankedPlacement.geometry (h : T.RankedPlacement R g legal ok o)
    (starts : ∀ i ∈ R.jobs, X.start i ∈ R.times) :
    (T.seatTree R starts o).Geometry (stages D-1) g (fun x => legal (x / enlargement D)) ok := by
  let V := T.seatTree R starts o
  have he (i : ι) : V.X.height i / enlargement D = T.rounded.height i :=
    mul_div_cancel_left₀ _ (enlarge_pos D).ne'
  refine ⟨?_,?_,?_,?_,h.free_left,h.free_right⟩
  · intro q hq
    rw [Nat.sub_add_cancel (stages_pos T.large)] at hq
    rw [he]
    exact h.eligible q hq
  · intro t ht
    rw [T.rank_eq R starts o]
    exact h.compatible t ht
  · intro x j hx ht hl
    have hh := h.tiny_shared _ j (div_pos hx (enlarge_pos D))
      ((div_le_iff₀' (enlarge_pos D)).mpr ht) hl
    exact ⟨hh.1,fun y hy hy' => hh.2 _ (div_pos hy (enlarge_pos D))
      ((div_le_iff₀' (enlarge_pos D)).mpr hy')⟩
  · intro i hi
    rw [he]
    exact h.overflow i hi

private theorem sum_div {α : Type} (s : Finset α) (f : α → ℚ) (x : ℚ) :
    (∑ i ∈ s, f i) / x = ∑ i ∈ s, f i / x := by
  simp only [div_eq_mul_inv, sum_mul]

theorem nominal_budget (starts : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (hz : (T.seatTree R starts o).Restored (stages D-1) g
      (fun x => legal (x / enlargement D)) ok z)
    (t : ℚ) (ht : t ∈ R.times) (j : δ) :
    ∑ i ∈ active T.rounded R.jobs t, z i j / enlargement D ≤
      (∑ q ∈ T.rankedAt R t, if g q = j then T.rounded.height q.label else 0) +
      (if o = j then 5/(2*D:ℚ) else 0) := by
  let V := T.seatTree R starts o
  have he := enlarge_pos D
  have hb := div_le_div_of_nonneg_right (hz.budget t ht j) he.le
  rw [T.rank_eq R starts o, add_div, sum_div, sum_div] at hb
  refine hb.trans (add_le_add (le_of_eq ?_) ?_)
  · apply sum_congr rfl
    intro q _
    split
    · exact mul_div_cancel_left₀ _ he.ne'
    · exact zero_div _
  · change (if o = j then ((V.H.card:ℚ)+1)*V.F + ((stages D-1:ℕ):ℚ)*error D else 0) /
      enlargement D ≤ _
    split
    · exact (div_le_self (add_nonneg
        (mul_nonneg (by positivity) V.f_pos.le) (mul_nonneg (by positivity) (error_pos T.large).le))
        (enlargement_ge D)).trans (T.cost_bound R starts o)
    · exact (zero_div _).le

theorem RankedPlacement.restore (h : T.RankedPlacement R g legal ok o)
    (starts : ∀ i ∈ R.jobs, X.start i ∈ R.times) :
    ∃ z, T.NominalPlacement R g legal ok o z := by
  let V := T.seatTree R starts o
  have he := enlarge_pos D
  have hα : V.α = 1/(((stages D-1)+1:ℕ):ℚ) := by
    rw [Nat.sub_add_cancel (stages_pos T.large)]
    rfl
  obtain ⟨z,hz⟩ := (h.geometry starts).restore hα (T.envelope_limit R)
  have hp (i : ι) (j : δ) (h : 0 < z i j / enlargement D) : 0 < z i j :=
    (div_pos_iff_of_pos_right he).mp h
  refine ⟨fun i j => z i j / enlargement D, fun i j => div_nonneg (hz.nonneg i j) he.le,
    ?_,?_,?_,?_,?_,nominal_budget starts hz⟩
  · intro i
    rw [← sum_div,hz.total]
    exact mul_div_cancel_left₀ _ he.ne'
  · intro i hi
    obtain ⟨j,hj⟩ := hz.single i ((mul_lt_mul_iff_right₀ he).mpr hi)
    refine ⟨j,fun k => ?_⟩
    rw [hj]
    split
    · exact mul_div_cancel_left₀ _ he.ne'
    · exact zero_div _
  · intro i hi j hj
    have hl := hz.eligible i hi j (hp i j hj)
    change legal (enlargement D * T.rounded.height i / enlargement D) j at hl
    rwa [mul_div_cancel_left₀ _ he.ne'] at hl
  · intro t ht i hi k hk hne j l hj hl
    exact hz.compatible t ht i hi k hk hne j l (hp i j hj) (hp k l hl)
  · intro i hi j hj hn t ht ha
    rw [← T.rank_eq R starts o]
    exact hz.trace i hi j (hp i j hj) hn t ht ha

end DSA.Parameters.Trial
