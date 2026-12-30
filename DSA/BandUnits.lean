/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.UnitPaths
public import DSA.BandScore

@[expose] public section

/-!
# Representatives for changes of the band tests

Only the requests of the given rank which actually occur in this unit
are used in its partition. Intervals in the auxiliary instance refer to
the clock of elementary slots, so a virtual interval contributes its own
endpoints, even if the original request started earlier.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t v : ℚ} {q : Ranked ι} {d s : ℕ}
    {V : Node ι} {u : ℤ}

theorem timeRoot (hv : V ∈ T.copies d) (ht : t ∈ V.times) : t ∈ T.root.times := by
  obtain ⟨W,hw,hh,_⟩ := ancestor hv (Nat.zero_le d)
  rw [← level_start.mp hw]
  exact hh ht

noncomputable def inUnitJobs (T : Trial X D H) (d : ℕ) (V : Node ι) (u : ℤ) : Finset (Ranked ι) := by
  classical
  exact T.ranks.filter fun q => q.depth = d ∧ ∃ t ∈ T.onUnit d V u, q ∈ T.rankedAt T.root t

theorem inUnitJobs_mem : q ∈ T.inUnitJobs d V u ↔ q ∈ T.ranks ∧ q.depth = d ∧
    ∃ t ∈ T.onUnit d V u, q ∈ T.rankedAt T.root t := by
  classical
  exact mem_filter

theorem inUnit_width (hv : V ∈ T.copies d) (hu : u ∈ T.units d V) :
    width T.rankedInstance (T.inUnitJobs d V u) ≤ 3*(1+2*(base D : ℚ)) := by
  obtain ⟨b,hb⟩ := markOfUnit hv hu
  have he : 2 / error D = 2 * (base D : ℚ) := by simp [error]
  rw [← he]
  apply le_trans _ (rank_width (X := T.envelopes) (s := b) (U := V) (p := stages D)
    T.root_starts (T.envelope_limit T.root) (markSize_pos T.large) (mark_small T.large)
    (error_pos T.large) (T.inUnitJobs d V u) (fun q hq => Ranked.mem_family.mp
      (inUnitJobs_mem.mp hq).1) ?_ ?_)
  · exact sum_le_sum fun q _ =>
      le_mul_of_one_le_left (T.rounded.pos q.label).le (enlargement_ge D)
  · intro q hq
    obtain ⟨_,he,t,ht,hq⟩ := inUnitJobs_mem.mp hq
    obtain ⟨hh,ha⟩ := ranked_valid hq
    have hc := hh.2.1.node
    rw [he] at hc
    exact level_unique hc hv (hh.original ha).1 (onUnit_mem.mp ht).1
  · intro q hq
    obtain ⟨_,_,t,ht,hq⟩ := inUnitJobs_mem.mp hq
    exact ⟨t,hb t ht,(ranked_valid hq).2⟩

noncomputable def bandPart (T : Trial X D H) (d : ℕ) (V : Node ι) (u : ℤ) (t : ℚ) :=
  Time.part T.rankedInstance (T.inUnitJobs d V u) (1/(base D : ℚ)^120) (T.clock t)

theorem bandPart_small (hv : V ∈ T.copies d) (hu : u ∈ T.units d V) (t : ℚ) :
    T.bandPart d V u t < (base D)^124 := by
  have hd := T.large
  have hb := base_large hd
  have hs : (32 : ℚ) ≤ base D := by exact_mod_cast (show 32 ≤ base D by omega)
  have hp : (0 : ℚ) < base D := by linarith
  apply Nat.floor_lt (div_nonneg (Time.variation_nonneg _ _ _) (by positivity)) |>.mpr
  rw [Nat.cast_pow,div_lt_iff₀ (by positivity),← mul_div_assoc,mul_one,
    show (124:ℕ) = 4+120 from rfl,pow_add,mul_div_cancel_right₀ _ (by positivity)]
  have he := (Time.variation_le T.rankedInstance (T.inUnitJobs d V u) (T.clock t)).trans
    (mul_le_mul_of_nonneg_left (inUnit_width hv hu) (by norm_num))
  apply lt_of_le_of_lt he
  apply lt_of_lt_of_le _ (pow_le_pow_right₀ (show (1:ℚ) ≤ base D by linarith) (show 2 ≤ 4 by decide))
  nlinarith

noncomputable def bandReps (T : Trial X D H) (d : ℕ) (V : Node ι) (u : ℤ) :=
  (T.onUnit d V u).filter fun t =>
    ∀ v ∈ T.onUnit d V u, T.bandPart d V u v = T.bandPart d V u t → t ≤ v

theorem bandReps_mem : t ∈ T.bandReps d V u → t ∈ T.onUnit d V u :=
  fun ht => (mem_filter.mp ht).1

theorem bandRep (ht : t ∈ T.onUnit d V u) :
    ∃ v ∈ T.bandReps d V u, T.bandPart d V u t = T.bandPart d V u v := by
  let B := (T.onUnit d V u).filter fun v => T.bandPart d V u v = T.bandPart d V u t
  have hn : B.Nonempty := ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩
  obtain ⟨hv,he⟩ := mem_filter.mp (min'_mem B hn)
  refine ⟨_,mem_filter.mpr ⟨hv,?_⟩,he.symm⟩
  intro v hv' hh
  exact min'_le B v (mem_filter.mpr ⟨hv',hh.trans he⟩)

theorem bandReps_count (hv : V ∈ T.copies d) (hu : u ∈ T.units d V) :
    (T.bandReps d V u).card ≤ (base D)^124 := by
  apply le_trans _ (card_range ((base D)^124)).le
  refine card_le_card_of_injOn (T.bandPart d V u) (fun t _ => mem_range.mpr
    (bandPart_small hv hu t)) ?_
  intro t ht v ht' he
  exact le_antisymm ((mem_filter.mp ht).2 _ (bandReps_mem ht') he.symm)
    ((mem_filter.mp ht').2 _ (bandReps_mem ht) he)

end DSA.Parameters.Trial
