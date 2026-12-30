/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Wire
public import DSA.Hardness.GridTime

@[expose] public section

namespace DSA.Hardness.Wire
namespace Array


/-!
## Printing the rows around a calendar

The tests starting at time zero are the roots. All of them stop
at time one, independently of their row. The others have both
endpoints translated by twice the side length.
-/

def blocks (u : ℕ) := (List.range (2*u)).product (List.range u)
def cells (u : ℕ) := (List.range (2*u)).product (List.range (2*u))

def border (u a T : ℕ) (middle : List Job) : List Job :=
  let z := 2*u+(T+1)
  (blocks u).map (fun b => (0,b.1+1,4*a)) ++
  ((cells u).map (fun c => (c.1+1,z+c.2+1,a)) ++
  (middle ++
  ((cells u).map (fun c => (z,z+c.2+1,a)) ++
  (((blocks u).filter (fun b => decide (b.1 ≠ 0 ∨ b.2 ≠ 0))).map
    (fun b => (z+b.1+1,z+2*u+1,4*a)) ++
   [(z+1,z+2*u+1,2*a),(z+1,z+2*u+1,2*a)]))))

def core (u a : ℕ) (l : List Job) : List Job :=
  (blocks u).map (fun b => (b.1+1,2*u+1,2*a)) ++
    (l.filter (fun j => decide (j.1 ≠ 0))).map
      (fun j => (2*u+j.1,2*u+j.2.1,j.2.2))

variable {u a : ℕ} {I : Type} {S : Prefix I} {l : List Job}

theorem blocks_ok (u : ℕ) :
    Prints (fun b : Grid.Block u => (b.1.val,b.2.val)) (blocks u) :=
  (Prints.range (2*u)).product (Prints.range u)

theorem cells_ok (u : ℕ) :
    Prints (fun c : Grid.Cell u => (c.1.val,c.2.val)) (cells u) :=
  (Prints.range (2*u)).product (Prints.range (2*u))

theorem core_ok (P : Grid.Middle u a S) (h : Prints (job S) l)
    (stop : ∀ b, S.stop (P.parent b).val = 1) :
    Prints (fun i => (Grid.issue P i,2*u+S.stop i,S.height i)) (core u a l) := by
  let root : I → Prop := fun i => S.start i = 0
  let e := (Equiv.sumCongr P.parent (Equiv.refl {i // ¬root i})).trans (Equiv.sumCompl root)
  have later := h.select (fun j => decide (j.1 ≠ 0)) (fun i => S.start i ≠ 0) (fun _ => decide_eq_true_iff)
  refine (((blocks_ok u).map (fun b => (b.1+1,2*u+1,2*a))).append
    (later.map (fun j => (2*u+j.1,2*u+j.2.1,j.2.2)))).equiv e ?_
  rintro (b|i)
  · change (_,_,_) = (Grid.issue P (P.parent b).val,2*u+S.stop (P.parent b).val,S.height (P.parent b).val)
    rw [Grid.issue_parent,stop,P.size]
  · change (2*u+S.start i.val,_,_) = (Grid.issue P i.val,_,_)
    rw [Grid.issue,dite_eq_right i.property]
    rfl

theorem border_ok (hu : 0 < u) (ha : 0 < a) (P : Grid.Middle u a S)
    (h : Prints (fun i => (Grid.issue P i,2*u+S.stop i,S.height i)) l) :
    Prints (job (Grid.tape hu ha P)) (border u a S.T l) := by
  let z := Grid.afterTests u S
  have finals := (blocks_ok u).select (fun b => decide (b.1 ≠ 0 ∨ b.2 ≠ 0))
    (fun b => b.1.val ≠ 0 ∨ b.2.val ≠ 0) (by simp)
  have corners : Prints (fun _ : Bool => (z+1,z+2*u+1,2*a))
      [(z+1,z+2*u+1,2*a),(z+1,z+2*u+1,2*a)] :=
    ⟨[true,false],by simp,by intro i; cases i <;> simp,rfl⟩
  have endRows := (finals.map (fun b => (z+b.1+1,z+2*u+1,4*a))).append corners
  have endCells := ((cells_ok u).map (fun c => (z,z+c.2+1,a))).append endRows
  have walls := ((cells_ok u).map (fun c => (c.1+1,z+c.2+1,a))).append (h.append endCells)
  refine (((blocks_ok u).map (fun b => (0,b.1+1,4*a))).append walls).congr ?_
  rintro (b|c|i|c|b|k) <;> rfl

end Array
end DSA.Hardness.Wire
