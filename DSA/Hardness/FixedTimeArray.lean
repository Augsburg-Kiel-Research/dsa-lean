/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireArray
public import DSA.Hardness.WireSplice
public import DSA.Hardness.Six

@[expose] public section

/-!
# Printing square arrays with fixed heights

The three-height array uses temporary and late pairs of heights 5
and 6 in every cell. Each end of the remaining column gets two
requests of height 5 and one of height 6. The six-height array uses
a plain red parent per block, followed by the supplied calendar.
-/

namespace DSA.Hardness.Wire.Array

variable {u : ℕ} {I : Type} {S : Prefix I} {l : List Job}

def three (u T : ℕ) (l : List Job) : List Job :=
  let t := 2*u+1
  let z := t+(T+1)
  let pairs := (cells u).product [5,6]
  (blocks u).map (fun b => (0,b.1+1,32)) ++
  ((cells u).map (fun c => (c.1+1,z+c.2+1,5)) ++
  (pairs.map (fun p => (p.1.1+1,t,p.2)) ++
  (l.map (fun j => (t+j.1,t+j.2.1,j.2.2)) ++
  (pairs.map (fun p => (z,z+p.1.2+1,p.2)) ++
  (((blocks u).filter (fun b => decide (b.1 ≠ 0 ∨ b.2 ≠ 0))).map
    (fun b => (z+b.1+1,z+2*u+1,32)) ++
   [5,5,6,5,5,6].map (fun h => (z+1,z+2*u+1,h)))))))

theorem three_ok (hu : 0 < u) (h : Prints (job S) l) :
    Prints (job (Three.Array.tape u hu S)) (three u S.T l) := by
  let t := Three.Array.beginTests u
  let z := Three.Array.afterTests u S
  have small : Prints Three.Array.small [5,6] :=
    ⟨[false,true],by simp,by intro i; cases i <;> simp,rfl⟩
  have pairs := (cells_ok u).product small
  have ends : Prints (fun p : Bool × Fin 3 => Three.Array.edgeSize p.2) [5,5,6,5,5,6] := by
    have e : Prints Three.Array.edgeSize [5,5,6] :=
      ⟨List.finRange 3,List.nodup_finRange _,fun _ => List.mem_finRange _,rfl⟩
    exact (small.product e).map Prod.snd
  have finals := (blocks_ok u).select (fun b => decide (b.1 ≠ 0 ∨ b.2 ≠ 0))
    (fun b => b.1.val ≠ 0 ∨ b.2.val ≠ 0) (by simp)
  have corners := ends.map (fun a => (z+1,z+2*u+1,a))
  have columns := (finals.map (fun b => (z+b.1+1,z+2*u+1,32))).append corners
  have later := (pairs.map (fun p => (z,z+p.1.2+1,p.2))).append columns
  have tests := (h.map (fun j => (t+j.1,t+j.2.1,j.2.2))).append later
  have temps := (pairs.map (fun p => (p.1.1+1,t,p.2))).append tests
  have walls := ((cells_ok u).map (fun c => (c.1+1,z+c.2+1,5))).append temps
  refine (((blocks_ok u).map (fun b => (0,b.1+1,32))).append walls).congr ?_
  rintro (b|c|p|i|p|b|k) <;> rfl

def six (u T : ℕ) (l : List Job) : List Job :=
  let roots := (blocks u).map (fun _ => ((0,1,24,true) : Item))
  border u 12 (1+T) (core u 12 (Wire.join 0 T roots l))

theorem six_ok (hu : 0 < u) (h : Prints (job S) l) :
    Prints (job (Grid.tape hu (by decide : 0 < 12)
      (Grid.simple (u := u) (by decide : 0 < 12) S))) (six u S.T l) := by
  have roots : Prints (item (Grid.plain (Grid.Block u) (by decide : 0 < 2*12)).P)
      ((blocks u).map (fun _ => (0,1,24,true))) :=
    (blocks_ok u).map (fun _ => (0,1,24,true))
  let P := Grid.simple (u := u) (by decide : 0 < 12) S
  exact border_ok hu (by decide) P (core_ok P (prints_join roots h) (by intro b; rfl))

end DSA.Hardness.Wire.Array
