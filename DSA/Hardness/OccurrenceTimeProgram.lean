/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceTimeSlots
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite

@[expose] public section

/-!
# A uniform program for a contracted tower

Counts zero and one require no table. Every other count selects its
depth by the ceiling logarithm, builds a complete table, contracts
the occupied slots and renames both parts of the target dart.
-/

namespace DSA.Hardness.Expansion
open Cslib Turing.MultiTapeTM

variable {B D V : Type} {n b d : ℕ} (H : RotationMap B D) (name : B ≃ Fin b)
  (ports : B ≃ (Fin 2 → D × D)) (f : D × D ≃ Fin d)

def towerRotation (hb : 1 < b) (arg : ℕ × ℕ × Fin (b*d)) : ℕ × Fin (b*d) :=
  if 1 < arg.1 then
    let table := TowerTable.build (H.reindex name) (name.symm.trans ports) (by omega) arg.1
    let target := TowerTable.contract (by omega : 0 < b) table arg.1
      (arg.2.1,port b f arg.2.2)
    (target.1,(port b f).symm target.2)
  else arg.2

theorem towerRotation_eq (s : Sequence b d)
    (same : ∀ i p, s.next i p = ((tower H name ports i).relabel f).rot p)
    (e : Fin n ≃ V) (x : V) (p : Fin (b*d)) :
    towerRotation H name ports f s.radix (n,(e.symm x).val,p) =
      ((e.symm (s.rotate e (x,p)).1).val,(s.rotate e (x,p)).2) := by
  by_cases hn : 1 < n
  · have hb : 0 < b := Nat.lt_trans (by decide : 0 < 1) s.radix
    let table := TowerTable.build (H.reindex name) (name.symm.trans ports) hb n
    let g := s.next (level b n)
    have len : table.length = b^(level b n+1) :=
      TowerTable.length_iterate _ _ _ _
    have read (i : Fin (b^(level b n+1))) (j : Fin d) : table.lookup i.val (f.symm j) =
        ((g (i,j)).1.val,f.symm (g (i,j)).2) := by
      unfold g
      rw [same]
      let z := (tower H name ports (level b n)).rot (i,f.symm j)
      change _ = (z.1.val,f.symm (f z.2))
      rw [f.symm_apply_apply]
      exact tower_lookup H name ports hb n i (f.symm j)
    have eq := contract_eq e f hb (level_size s.radix hn).2 g (s.sym _) table len read (x,p)
    simp only [towerRotation,Sequence.rotate,hn,ite_true,dite_true]
    change (fun u : ℕ × Fin b × (D × D) => (u.1,(port b f).symm u.2))
      (TowerTable.contract hb table n (query b e f (x,p))) = _
    rw [eq]
    simp only [query,Equiv.symm_apply_apply]
    rfl
  · simp [towerRotation,Sequence.rotate,hn]

theorem towerRotation_time [Fintype D] (hb : 1 < b) (label : Fin (b*d) ↪ List Bool) :
    ComputableInPolyTime (towerRotation H name ports f hb)
      (encProd encUnary (encProd encUnary label)) (encProd encUnary label) := by
  let row := encFinite (Fin b × (D × D))
  let lab := encFinite D
  have count := ComputableInPolyTime.fst encUnary (encProd encUnary label)
  have rest := ComputableInPolyTime.snd encUnary (encProd encUnary label)
  have guard := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 1).prod count)
  have encode : ComputableInPolyTime (port b f) label row := .of_finite _
  have decode : ComputableInPolyTime (port b f).symm row label := .of_finite _
  have build := (TowerTable.polytime_build (H.reindex name) (name.symm.trans ports) hb lab).comp
    count
  have run := (TowerTable.polytime_contract (by omega : 0 < b) lab row).comp
    (build.prod (count.prod (rest.fst'.prod (encode.comp rest.snd'))))
  exact guard.ite_decide (run.fst'.prod (decode.comp run.snd')) rest

end DSA.Hardness.Expansion
