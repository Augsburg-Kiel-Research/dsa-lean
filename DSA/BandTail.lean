/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BandGate

@[expose] public section

/-!
# Summing the conditional band charges

Each atom of an envelope counts at the minimum level used in its test.
Since point levels never decrease, the final threshold tails pay for all
these envelopes simultaneously, even at different sources.
-/

namespace DSA.Parameters.Trial.Witness
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} (h : T.Witness y) (z : Coins ι D)
    {t : ℚ} {q : Ranked ι} {x : T.Atom y}

theorem history (t : ↥T.root.times) (a : T.State y) (k : Ranked ι → Bool) (fs : List (Frame D)) :
    History (T.mesh y).mass (fun x => (a.value x).point) (h.walk t a k fs)
      (fun x => ((T.lastState y a fs).value x).point) := by
  induction fs generalizing a k with
  | nil => exact .nil _
  | cons f fs ih =>
    rw [walk,lastState]
    have ho := ((h.measure f a k).observed a.value (T.mesh y).mass).transition
    have hh := ih (T.advance y f.depth f.stops a) (T.remain y f a k)
    rw [← h.measure_after f a k] at hh
    exact .cons ho hh

theorem beforeLevel_le_final (hq : q ∈ T.rankedAt T.root t) (hx : x ∈ T.strip y q.label) :
    h.beforeLevel z t q ≤ ((finalGrid T y z t).value x).point.level :=
  (h.minLevel_le hx).trans (T.gridState_mono y z t x (ranked_valid hq).1.1)

theorem tail_charge (t : ℚ) (u : Fin D) :
    (∑ q ∈ T.rankedAt T.root t, if u ≤ h.beforeLevel z t q then T.rounded.height q.label else 0) ≤
      Reserve.high (T.mesh y).mass u (fun x => ((finalGrid T y z t).value x).point) := by
  classical
  let Q := (T.rankedAt T.root t).filter fun q => u ≤ h.beforeLevel z t q
  let E (q : Ranked ι) := T.strip y q.label
  have hd : Set.PairwiseDisjoint (↑Q) E := fun q hq r hr =>
    h.ranked_apart (mem_filter.mp hq).1 (mem_filter.mp hr).1
  rw [← sum_filter]
  apply (sum_le_sum (s := Q) fun q _ => h.size_le q.label).trans
  change (∑ q ∈ Q, ∑ x ∈ E q, (T.mesh y).mass x) ≤ _
  rw [← sum_biUnion hd,Reserve.high]
  simp only [Point.contribution]
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ((T.mesh y).mass_pos _).le)
  intro x hx
  obtain ⟨q,hq,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hm,he⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨mem_univ _,he.trans (h.beforeLevel_le_final z hm hx)⟩

theorem band_expectation (ht : t ∈ T.root.times)
    (he : h.Estimates (T.blank y) h.kept (T.route y z t)) :
    ∑ q ∈ T.rankedAt T.root t, rate (h.beforeLevel z t q) * T.rounded.height q.label ≤
      6 / ((D : ℚ)+1) := by
  classical
  let s : ↥T.root.times := ⟨t,ht⟩
  let Q := T.rankedAt T.root t
  let θ (q : ↥Q) := h.beforeLevel z t q
  let ht' (q : ↥Q) := T.rounded.height q.val.label
  have hw (x : T.Atom y) := ((T.mesh y).mass_pos x).le
  have hs : (D : ℚ) + 1 ≤ base D := by
    exact_mod_cast (show D + 1 ≤ base D by have := base_large T.large; omega)
  obtain ⟨_,tr,_⟩ := he.account (t := s) (T.route_slot y z t)
    (home := ∅) (empty_subset _) (by simp)
  have hh := h.history s (T.blank y) h.kept (T.route y z t)
  simp only [T.blank_value] at hh
  have hr := tr.from_start hw (T.mesh y).total (T.blank_value y)
  have hl : ((h.walk s (T.blank y) h.kept (T.route y z t)).length : ℚ) ≤ base D := by
    rw [walk_length,T.route_length,Nat.cast_le]
    exact (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^6))
  have hc (u : Fin D) : upperMass (classMass θ ht') u ≤
      Sample.counted u (h.walk s (T.blank y) h.kept (T.route y z t)) := by
    rw [classMass_upper]
    apply le_trans _ (hh.counted_bound rfl hw (T.mesh y).total.le u)
    have h₁ := h.tail_charge z t u
    rw [← sum_attach Q,attach_eq_univ] at h₁
    exact h₁
  have hn (u : Fin D) : 0 ≤ classMass θ ht' u := by
    apply sum_nonneg
    intro q _
    split
    · exact (T.rounded.pos _).le
    · exact le_rfl
  have h₂ := hr.band rfl hs hl _ hn hc
  rw [classMass_charge] at h₂
  rw [← sum_attach Q,attach_eq_univ]
  exact h₂

end DSA.Parameters.Trial.Witness
