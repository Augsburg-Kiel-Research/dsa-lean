/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupFit

@[expose] public section

set_option maxRecDepth 3500
namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}


def expand : Cmd :=
  branch .equal (reg 3) (reg 1) (inc 1 ▷ set (addr 0 (reg 1)) (.lit 0)) .skip

def extended (m : Mem) :=
  if m 3 = m 1 then write (write m 1 (m 1+1)) (loc 0 (m 1+1)) 0 else m

theorem expand_spec (I : Words) (h : m 1 + 1 ≤ B) :
    Runs B I expand m (extended m) 3 := by
  have hc := (register (B := B) (I := I) (m := m) (rfl : m 3 = m 3)).equal
    (register (rfl : m 1 = m 1))
  unfold expand extended
  split
  · rename_i he
    have hu := bump (I := I) (rfl : m 1 = m 1) h
    have ht : Term B I (write m 1 (m 1+1)) (reg 1) (m 1+1) := register (write_eq ..)
    have hx := hc.use (d := .skip) he (hu.seq ((at_loc ht 0).save (lit 0) (Nat.zero_le B)))
    exact hx
  · rename_i he
    have hx := hc.miss (c := inc 1 ▷ set (addr 0 (reg 1)) (.lit 0)) he ((Runs.skip _ _ _).weaken (by decide : 0 ≤ 2))
    exact hx

def install : Cmd :=
  expand ▷ set (addr 0 (reg 3)) (atRow (reg 3)+reg 2) ▷ set (addr 1 (reg 4)) (reg 3)

def installed (m : Mem) :=
  write (write (extended m) (loc 0 (m 3)) (m (loc 0 (m 3))+m 2)) (loc 1 (m 4)) (m 3)

theorem extended_same (m : Mem) {j : ℕ} (hj : j ≠ 1)
    (hj' : j ≠ loc 0 (m 1+1)) : extended m j = m j := by
  unfold extended
  split
  · rw [write_ne hj',write_ne hj]
  · rfl

theorem install_spec (I : Words) (h : m 1 + 1 ≤ B) (hc : m 3 ≤ m 1)
    (hf : m (loc 0 (m 3))+m 2 ≤ B) :
    Runs B I install m (installed m) 5 := by
  let a := extended m
  let b := write a (loc 0 (m 3)) (m (loc 0 (m 3))+m 2)
  have he : a 3 = m 3 := extended_same _ (by decide) (by unfold loc;omega)
  have ht : Term B I a (reg 3) (m 3) := register he
  have hu : Term B I a (atRow (reg 3)) (m (loc 0 (m 3))) :=
    (at_loc ht 0).get (extended_same _ (by unfold loc;omega) (by unfold loc;omega))
  have hv : Term B I a (reg 2) (m 2) :=
    register (extended_same _ (by decide) (by unfold loc;omega))
  have hw : Term B I b (reg 4) (m 4) :=
    register ((write_ne (by unfold loc;omega : 4 ≠ loc 0 (m 3)) _ _).trans
      (extended_same _ (by decide) (by unfold loc;omega)))
  have hx : Term B I b (reg 3) (m 3) :=
    register ((write_ne (by unfold loc;omega : 3 ≠ loc 0 (m 3)) _ _).trans he)
  have hy := (expand_spec I h).seq (((at_loc ht 0).save (hu.add hv) hf).seq
    ((at_loc hw 1).save hx (by omega)))
  exact hy

theorem installed_count (m : Mem) : installed m 1 = if m 3 = m 1 then m 1+1 else m 1 := by
  simp only [installed,extended,write,Function.update_apply]
  split_ifs <;> first | rfl | unfold loc at *;omega

theorem installed_other (m : Mem) (hj : j ≠ 1)
    (he : j ≠ loc 0 (m 1+1)) (hu : j ≠ loc 0 (m 3)) (hv : j ≠ loc 1 (m 4)) :
    installed m j = m j := by
  rw [installed,write_ne hv,write_ne hu,extended_same _ hj he]

theorem installed_load (m : Mem) (j : ℕ) :
    installed m (loc 0 j) =
    if j = m 3 then m (loc 0 j)+m 2 else if m 3 = m 1 ∧ j = m 1+1 then 0 else m (loc 0 j) := by
  by_cases hj : j = m 3
  · subst j
    rw [installed,write_ne (by unfold loc;omega : loc 0 (m 3) ≠ loc 1 (m 4)),write_eq,ite_eq_left rfl]
  simp only [installed,extended,write,Function.update_apply]
  split_ifs <;> try simp only [Function.update_apply]
  all_goals try split_ifs
  all_goals try rfl
  all_goals unfold loc at *;omega

theorem installed_tag (m : Mem) (j : ℕ) :
    installed m (loc 1 j) = if j = m 4 then m 3 else m (loc 1 j) := by
  simp only [installed,extended,write,Function.update_apply]
  split_ifs <;> try simp only [Function.update_apply]
  all_goals try split_ifs
  all_goals try rfl
  all_goals unfold loc at *;omega

end DSA.RAM.Grouping
