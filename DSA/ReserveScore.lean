/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.DrawSource
public import DSA.ReserveExclusion

/-!
# Reserve scores on the actual trial

The transition at depth d+1 uses the old index drawn at the last stop
through d. At an exposed point, ask whether that index is just below
the new threshold or reaches a specified virtual threshold.
-/

@[expose] public section

namespace DSA.Parameters.Trial
open Time Finset Reserve Fixing

abbrev RequestTest (D : ℕ) := Fin D × Option (Fin D) × Option (Fin D)

variable {ι : Type} [Fintype ι] {X : Instance ι} {D : ℕ} {H : ℚ}
    (T : Trial X D H) (y : ι → ℚ) (z : Coins ι D) (t : ℚ) (d s : ℕ) (j : RequestTest D)

def indexTest (j : RequestTest D) (i : Fin D) : Prop :=
  match j.2.2 with
  | none => i.val + 1 = Option.elim j.2.1 D Fin.val
  | some q => q ≤ i

instance (j : RequestTest D) (i : Fin D) : Decidable (indexTest j i) := by
  unfold indexTest
  split <;> infer_instance

noncomputable def reserveTerm (x : T.Atom y) (u : Raw D) : ℚ :=
  let a := (T.gridState y z t (d+1)).value x
  let c := T.action y (d+1) (T.schedule y z (d+1) t) x
  if a.point = .available j.1 ∧ a.next c = j.2.1 ∧ indexTest j (Draw.draw u j.1)
  then (T.mesh y).mass x else 0

noncomputable def reserveScore : Score D :=
  fun r u => if T.lastDraw y t r d = s then
    ∑ x ∈ (T.mesh y).rowAtoms r, T.reserveTerm y z t d j x u
    else 0

def ReserveTests : Prop :=
  ∀ d, d+1 < stages D → T.hasCopy (d+1) t → ∀ s ≤ d, ∀ j : RequestTest D,
    (∑ r, T.reserveScore y z t d s j r (T.coinAt z t r s)) ≤
      (∑ r, mean (T.reserveScore y z t d s j r)) + (1 / (base D : ℚ)^120 + 2 / (base D : ℚ)^30)

theorem reserveTerm_range (x : T.Atom y) (u : Raw D) :
    0 ≤ T.reserveTerm y z t d j x u ∧ T.reserveTerm y z t d j x u ≤ (T.mesh y).mass x := by
  unfold reserveTerm
  dsimp only
  split
  · exact ⟨((T.mesh y).mass_pos x).le,le_rfl⟩
  · exact ⟨le_rfl,((T.mesh y).mass_pos x).le⟩

theorem score_valid : ValidScore (T.reserveScore y z t d s j) := by
  intro r u
  unfold reserveScore
  split
  · exact ⟨sum_nonneg fun x _ => (T.reserveTerm_range y z t d j x u).1,
      (sum_le_sum fun x _ => (T.reserveTerm_range y z t d j x u).2).trans_eq
        ((T.mesh y).row_width r)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem threshold_fixed (z' : Coins ι D) (x : T.Atom y) :
    ((T.gridState y z t d).value x).threshold = ((T.gridState y z' t d).value x).threshold := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [gridState_act,gridState_act]
    unfold action schedule decision
    split_ifs <;> simp only [Status.act,Status.threshold_renew,ih]

theorem next_fixed (z' : Coins ι D) (x : T.Atom y) :
    ((T.gridState y z t (d+1)).value x).next (T.action y (d+1) (T.schedule y z (d+1) t) x) =
    ((T.gridState y z' t (d+1)).value x).next (T.action y (d+1) (T.schedule y z' (d+1) t) x) := by
  unfold Status.next
  simp only [← gridState_act,T.threshold_fixed y z t (d+1+1) z' x]

theorem score_prior {s : ℕ} {z z' : Coins ι D} (he : Before s z z') (t : ℚ) (d : ℕ)
    (j : RequestTest D) :
    T.reserveScore y z t d s j = T.reserveScore y z' t d s j := by
  funext r v
  unfold reserveScore
  split
  · rename_i hs
    apply sum_congr rfl
    intro x hx
    have hr : (T.mesh y).rowId x = r := (mem_filter.mp hx).2
    simp only [reserveTerm,point_known hr hs he,T.next_fixed y z t d z' x]
  · rfl

end DSA.Parameters.Trial
