/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ExpansionTower
public import DSA.Hardness.OccurrenceTimeTable
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Numbering the intermediate rotation tables

In a tower extension the high digit is the old vertex and the low
digit is the new base coordinate. The two consecutive lookups give
the rotation of the square and the return ports in reverse order.
-/

namespace DSA.Hardness.Expansion
open Cslib Cslib.RotationMap

variable {B D : Type} {b : ℕ} (H : RotationMap B D) (name : B ≃ Fin b)
  (ports : B ≃ (Fin 2 → D × D))

private theorem reversed (q : Fin 2 → D × D) (s r : D × D) :
    Fin.snoc (Fin.snoc (Fin.tail (Fin.tail q)) s) r = ![s,r] := by
  ext i <;> fin_cases i <;> rfl

theorem tower_iterate (hb : 0 < b) (i : ℕ) (x : Fin (b^(i+1))) (p : D × D) :
    ((TowerTable.next (H.reindex name) (name.symm.trans ports) hb)^[i]
      (TowerTable.initial (H.reindex name))).lookup x.val p =
      let z := (tower H name ports i).rot (x,p)
      (z.1.val,z.2) := by
  induction i generalizing p with
  | zero =>
    let v : Fin b := ⟨x.val,by simpa using x.isLt⟩
    rw [Function.iterate_zero_apply]
    have h := TowerTable.lookup_initial (H.reindex name) v p
    refine h.trans ?_
    simp only [tower,rot_reindex,reindexRot,Equiv.symm_apply_apply]
    rfl
  | succ i ih =>
    let t := (TowerTable.next (H.reindex name) (name.symm.trans ports) hb)^[i]
      (TowerTable.initial (H.reindex name))
    have h : x.val < t.length * b := by
      unfold t
      rw [TowerTable.length_iterate,← pow_succ]
      exact x.isLt
    let enc : Fin (b^(i+1)) × B ≃ Fin (b^(i+2)) :=
      ((Equiv.refl _).prodCongr name).trans
        (finProdFinEquiv.trans (finCongr (pow_succ b (i+1)).symm))
    let v := enc.symm x
    have low : (⟨x.val % b,Nat.mod_lt _ hb⟩ : Fin b) = name v.2 := by
      symm
      exact name.apply_symm_apply _
    have high : x.val / b = v.1.val := rfl
    rw [Function.iterate_succ_apply',TowerTable.lookup_next _ _ _ _ h,tower_update]
    simp only [TowerTable.nextRow,low,high,reindexRot,Equiv.symm_apply_apply,
      Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_symm,t,ih,update,reversed]
    dsimp only [v,enc]
    rw [Nat.mul_comm,Nat.add_comm]
    rfl

theorem tower_lookup (hb : 0 < b) (n : ℕ) (x : Fin (b^(level b n+1))) (p : D × D) :
    (TowerTable.build (H.reindex name) (name.symm.trans ports) hb n).lookup x.val p =
      let z := (tower H name ports (level b n)).rot (x,p)
      (z.1.val,z.2) :=
  tower_iterate H name ports hb _ x p

end DSA.Hardness.Expansion
