/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TransferCount
public import DSA.ReserveLifetime

@[expose] public section

/-!
# One comparison choice over the entire lifetime

Read the decision at the first active slot. The tree and period
consistency lemmas propagate it to every active slot. The comparison
is indexed by the draws on the tree, with no placement choices left
to the sweep.
-/

namespace DSA.Parameters.Trial
open Address Time Finset Reserve

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} {t : ℚ} {q : Ranked ι}

def initialIndex (T : Trial X D H) : Fin D := ⟨0,by have := T.large; omega⟩

def blank (T : Trial X D H) (y : ι → ℚ) : T.State y :=
  (T.mesh y).initial T.initialIndex (fun _ => ⟨0,Draw.samples_pos _⟩)

theorem blank_value (T : Trial X D H) (y : ι → ℚ) (x : T.Atom y) :
    ((T.blank y).value x).point = .available T.initialIndex :=
  (T.mesh y).initial_point _ _ _

noncomputable def sampleSlot (T : Trial X D H) (q : Ranked ι) : ℚ := by
  classical
  exact if h : q ∈ T.ranks then (T.ranked_occurs h).choose else 0

theorem sampled (T : Trial X D H) (hq : q ∈ T.ranks) :
    q ∈ T.rankedAt T.root (T.sampleSlot q) := by
  rw [sampleSlot,dite_eq_left hq]
  exact (T.ranked_occurs hq).choose_spec

namespace Witness

variable (h : T.Witness y) (z : Coins ι D)

noncomputable def kept (q : Ranked ι) : Bool := by
  classical
  exact decide (¬T.straddles y q.label ∧ ¬crosses h q)

theorem kept_spec : Passed h h.kept := by
  intro q
  simp [kept]

noncomputable def remote : Finset (Ranked ι) :=
  T.ranks.filter fun q => h.kept q ∧
    ¬T.survivors y (T.blank y) h.kept (T.route y z (T.sampleSlot q)) q

noncomputable def shares (q : Ranked ι) :=
  h.fraction T.initialIndex (T.blank y) h.kept (T.route y z (T.sampleSlot q)) q

noncomputable def finalGrid (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ) :=
  T.lastState y (T.blank y) (T.route y z t)

noncomputable def decisionAtHome (q : Ranked ι) : Choice D :=
  if h.kept q then (h.choose_home q.label (finalGrid T y z (T.sampleSlot q))).choose else .inl none

theorem home_spec (hq : q ∈ T.rankedAt T.root t) :
    T.AtSlot y (finalGrid T y z t) h.kept q (h.decisionAtHome z q) := by
  constructor
  · intro hm
    obtain ⟨hr,hp⟩ := (h.kept_spec q).mp hm
    rw [decisionAtHome,ite_eq_left hm]
    exact h.same_home z (T.sampled (T.ranked_iff.mp hq).1) hq hr hp (T.blank y)
      (h.choose_home _ _).choose_spec
  · intro hm
    exact ite_eq_right hm

theorem remote_sub : h.remote z ⊆ T.ranks := filter_subset _ _

theorem remote_iff (hq : q ∈ T.rankedAt T.root t) :
    q ∈ h.remote z ↔ h.kept q ∧ ¬T.survivors y (T.blank y) h.kept (T.route y z t) q := by
  classical
  have hm := (T.ranked_iff.mp hq).1
  rw [remote,mem_filter,and_iff_right hm]
  apply and_congr_right
  intro hk
  obtain ⟨hr,hp⟩ := (h.kept_spec q).mp hk
  rw [(h.lifetime z (T.sampled hm) hq hr hp (T.blank y) h.kept (fun _ _ => 0)).2.1]

theorem shares_eq (hq : q ∈ T.rankedAt T.root t) :
    h.shares z q = h.fraction T.initialIndex (T.blank y) h.kept (T.route y z t) q := by
  by_cases hk : h.kept q
  · obtain ⟨hr,hp⟩ := (h.kept_spec q).mp hk
    exact h.same_fraction z (T.sampled (T.ranked_iff.mp hq).1) hq hr hp _ _ _
  · funext c
    exact (h.weight_off hk _ c).trans (h.weight_off hk _ c).symm

theorem home_survives (hq : q ∈ T.staying (h.remote z) t) (hk : h.kept q) :
    T.survivors y (T.blank y) h.kept (T.route y z t) q := by
  obtain ⟨hh,hn⟩ := mem_staying.mp hq
  exact of_not_not fun he => hn ((h.remote_iff z hh).mpr ⟨hk,he⟩)

theorem count_shares (t : ℚ) :
    ((T.activePart (h.remote z) t).image (h.shares z)).card ≤ stages D * D := by
  classical
  obtain ⟨B,hb,hg⟩ := h.weight_choices (T.blank y) h.kept (T.route y z t)
    (seed T.initialIndex (Scales.error (base D)))
  rw [T.route_length] at hb
  refine le_trans (card_le_card ?_) hb
  intro v hv
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨hm,ht⟩ := activePart_mem.mp hq
  obtain ⟨hk,hn⟩ := (h.remote_iff z ht).mp hm
  rw [h.shares_eq z ht]
  exact hg q hk hn

theorem transfer_eq (t : ℚ) (c : Shared D) :
    T.transferMass (T.activePart (h.remote z) t) (h.shares z) c =
      ∑ q ∈ T.rankedAt T.root t, T.rounded.height q.label *
        h.fraction T.initialIndex (T.blank y) h.kept (T.route y z t) q c := by
  classical
  have he : T.activePart (h.remote z) t =
      (T.rankedAt T.root t).filter fun q => q ∈ h.remote z := by
    ext q
    rw [activePart_mem,mem_filter,and_comm]
  rw [transferMass,he,sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases hm : q ∈ h.remote z
  · rw [ite_eq_left hm,h.shares_eq z hq]
  rw [ite_eq_right hm,fraction]
  by_cases hk : h.kept q
  · rw [h.weight_home (h.home_survives z (mem_staying.mpr ⟨hq,hm⟩) hk),mul_zero]
  · rw [h.weight_off hk,mul_zero]

end Witness
end DSA.Parameters.Trial
