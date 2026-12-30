/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.OccurrenceTimeContract
public import DSA.Hardness.OccurrenceTimeTower

@[expose] public section

/-!
# Relating table answers to numbered slots

An outgoing port consists of one row and a tower port. On the way
back, division by the fiber size recovers the new row. The remainder
is the rank within the fiber, regardless of the choice of its names.
-/

namespace DSA.Hardness.Expansion
open Cslib Turing.MultiTapeTM

variable {V D : Type} {n m b d : ℕ}

def port (b : ℕ) (f : D × D ≃ Fin d) : Fin (b*d) ≃ Fin b × (D × D) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr f.symm)

def query (b : ℕ) (e : Fin n ≃ V) (f : D × D ≃ Fin d) (x : V × Fin (b*d)) :=
  ((e.symm x.1).val,port b f x.2)

private theorem unslot (e : Fin n ≃ V) (f : D × D ≃ Fin d) (w : Fin (b*n) × Fin d) :
    query b e f ((slots e b d).symm w) =
      (w.1.val % n,(w.1.divNat,f.symm w.2)) := by
  change ((e.symm (e w.1.modNat)).val,
    ((Equiv.refl _).prodCongr f.symm)
      (finProdFinEquiv.symm (finProdFinEquiv (w.1.divNat,w.2)))) = _
  rw [e.symm_apply_apply,finProdFinEquiv.symm_apply_apply]
  rfl

theorem contract_eq (e : Fin n ≃ V) (f : D × D ≃ Fin d) (hb : 0 < b)
    (h : m ≤ b*n) (p : Equiv.Perm (Fin m × Fin d)) (sym : Function.Involutive p)
    (table : TowerTable D) (len : table.length = m)
    (read : ∀ i : Fin m, ∀ j : Fin d, table.lookup i.val (f.symm j) =
      ((p (i,j)).1.val,f.symm (p (i,j)).2)) (x : V × Fin (b*d)) :
    TowerTable.contract hb table n (query b e f x) = query b e f (contract e h p sym x) := by
  let w := slots e b d x
  change TowerTable.contract hb table n (query b e f x) =
    query b e f ((slots e b d).symm (padded h p w))
  change (if w.1.val < table.length then
      let z := table.lookup w.1.val (f.symm w.2)
      (z.1 % n,(⟨(z.1 / n) % b,Nat.mod_lt _ hb⟩,z.2))
    else query b e f x) = _
  rw [len]
  unfold padded
  by_cases hw : w.1.val < m
  · rw [ite_eq_left hw,dite_eq_left hw,unslot,read ⟨_,hw⟩ w.2]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    exact Nat.mod_eq_of_lt (Fin.divNat (Fin.castLE h (p (⟨_,hw⟩,w.2)).1)).isLt
  · rw [ite_eq_right hw,dite_eq_right hw]
    exact congrArg (query b e f) ((slots e b d).symm_apply_apply x).symm

end DSA.Hardness.Expansion
