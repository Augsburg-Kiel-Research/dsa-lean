/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveScoreSum

/-!
# Reserve means and observations

The width of each exposed atom is multiplied by the probability of
hitting the prescribed index or tail. The score for the fixed source
coin recovers the old index of every exposed atom.
-/

@[expose] public section

namespace DSA.Parameters.Trial
open Time Finset Reserve Fixing

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    {T : Trial X D H} {y : ι → ℚ} (z : Coins ι D) {t : ℚ} (d : ℕ)
    (j : RequestTest D) (u : Fin D) (v : Option (Fin D))

def indexProb (j : RequestTest D) :=
  mean (fun w : Raw D => if indexTest j (Draw.draw w j.1) then (1:ℚ) else 0)

theorem indexProb_old : indexProb (u,v,none) ≤ rate u := by
  apply Draw.band_le u (fun i => indexTest (u,v,none) i)
  intro i k hi hk
  exact Fin.ext (Nat.succ.inj (Eq.trans hi (Eq.symm hk)))

theorem indexProb_virtual {u q : Fin D} (hu : u ≤ q) :
    indexProb (u,v,some q) = weight q / weight u :=
  Draw.tail_mean hu

theorem reservePlayed_eq (ht : t ∈ T.root.times) (x : T.Atom y) :
    let a := (T.gridState y z t (d+1)).value x
    let c := T.action y (d+1) (T.schedule y z (d+1) t) x
    T.reservePlayed y z t d j x =
      if a.point = .available j.1 ∧ a.next c = j.2.1 ∧ indexTest j a.index
      then (T.mesh y).mass x else 0 := by
  let a := (T.gridState y z t (d+1)).value x
  by_cases hp : a.point = .available j.1
  · have hn : ¬ a.frozen := by
      intro h
      rw [Status.point_frozen h] at hp
      contradiction
    have hh := own_draw z ht (rfl : (T.mesh y).rowId x = _) rfl hn
    rw [hp,Point.level] at hh
    simp only [reservePlayed,reserveTerm,hh]
  · dsimp [a] at hp
    simp only [reservePlayed,reserveTerm,hp,false_and,ite_false]

theorem hit_iff_old (a : Status D) (c : Status.Action D) :
    a.hit c = some (u,v) ↔
      a.point = .available u ∧ a.next c = v ∧ indexTest (u,v,none) a.index := by
  unfold Status.hit
  cases a.point with
  | frozen i => simp
  | available i =>
    by_cases h : a.next c = v
    · simp [indexTest,h,ite_eq_iff']
      exact Or.inl
    · simp [h,ite_eq_iff']

namespace Witness

variable (h : T.Witness y) (keep : Ranked ι → Bool)

noncomputable def sampleAt (t : ℚ) (d : ℕ) : Sample ℚ (Address.Cell D) T.Slot D :=
  (h.measure (T.frame y z d t) (T.gridState y z t d) keep).sample
    (T.gridState y z t d).value (T.mesh y).mass

theorem mean_eq (t : ℚ) :
    (∑ x, mean (T.reserveTerm y z t d j x)) =
      (h.sampleAt z keep t (d+1)).exposure j.1 j.2.1 * indexProb j := by
  let a := T.gridState y z t (d+1)
  let c := T.action y (d+1) (T.schedule y z (d+1) t)
  let w (x) := if (a.value x).point = .available j.1 ∧ (a.value x).next (c x) = j.2.1
    then (T.mesh y).mass x else 0
  change _ = (∑ x, w x) * indexProb j
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [indexProb,← mean_scale]
  congr 1
  funext b
  simp only [reserveTerm,w,a,c]
  split_ifs <;> simp_all

theorem observed_old (ht : t ∈ T.root.times) (b : T.Slot) :
    (∑ x, T.reservePlayed y z t d (u,v,none) x) =
      (h.sampleAt z keep t (d+1)).oldIndex u v b := by
  apply sum_congr rfl
  intro x _
  simp only [reservePlayed_eq z d _ ht,hit_iff_old]
  rfl

theorem observed_virtual (ht : t ∈ T.root.times) (q : Fin D) :
    (∑ x, T.reservePlayed y z t d (u,v,some q) x) =
      (h.sampleAt z keep t (d+1)).passing u v q := by
  apply sum_congr rfl
  intro x _
  rw [reservePlayed_eq z d _ ht]
  rfl

end Witness

end DSA.Parameters.Trial
