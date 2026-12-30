/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.FrontTimeProgram
public import DSA.Hardness.FixedTimeArrayProgram
public import DSA.Hardness.GridOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

@[expose] public section

/-!
# Printing ordinary divisions in the logarithmic grids

The initial state contains one red root per block. The ordinary
division step works simultaneously on all roots. The blue jobs alive
at the end are then extended across the supplied test interval.
-/

namespace DSA.Hardness.Wire.Array
open Front
open Turing.MultiTapeTM ComputableInPolyTime

namespace Tree

def initial (r a : ℕ) : State :=
  (0,a,(blocks r).map (fun _ => root a))

def run (r d b : ℕ) : State := Front.step^[d] (initial r (3^d*b))

variable {r b : ℕ}

theorem spec (r d : ℕ) (hb : 0 < b) :
    let B := Grid.build (Grid.Block r) d b hb
    (run r d b).1 = B.P.T ∧ (run r d b).2.1 = b ∧
      Prints (item B.P) (run r d b).2.2 := by
  induction d generalizing b with
  | zero =>
    rw [run,pow_zero,one_mul,Function.iterate_zero_apply]
    exact ⟨rfl,rfl,(blocks_ok r).map (fun _ => root b)⟩
  | succ d ih =>
    have eq : run r (d+1) b = Front.step (run r d (3*b)) := by
      rw [run,run,pow_succ,Nat.mul_assoc,Function.iterate_succ_apply']
    obtain ⟨t,u,g⟩ := ih (b := 3*b) (by omega)
    rw [eq,Front.step,t,u,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact ⟨rfl,rfl,grow_spec g hb⟩

theorem root_stop (d : ℕ) (hb : 0 < b) (w : Grid.Block r) :
    (Grid.build (Grid.Block r) d b hb).P.stop (Grid.parent (Grid.Block r) d hb w).val = 1 := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih =>
    let hb' : 0 < 3*b := by omega
    let B := Grid.build (Grid.Block r) d (3*b) hb'
    let j := (Grid.parent (Grid.Block r) d hb' w).val
    change B.P.nextStop j = 1
    have le : B.P.stop j = 1 := ih hb'
    have red : B.P.red j = true := Grid.parent_red _ _ hb' _
    simp only [Prefix.nextStop,Prefix.base,le,red,ite_true,Nat.add_zero]
    split <;> omega

theorem stages (r a i : ℕ) :
    let s := Front.step^[i] (initial r a)
    s.1 = 8*i ∧ s.2.1 ≤ a ∧ s.2.2.length ≤ 8^i*(2*r*r) ∧
      ∀ u ∈ s.2.2, Front.Small s.1 a u := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply,initial,pow_zero,one_mul,Nat.mul_zero]
    refine ⟨trivial,le_rfl,?_,?_⟩
    · have eq : (blocks r).length = (List.range (2*r)).length * (List.range r).length :=
        List.length_product _ _
      rw [List.length_map,eq,List.length_range,List.length_range]
    · intro u hu
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
      simp only [Front.Small,root]
      omega
  | succ i ih =>
    let s := Front.step^[i] (initial r a)
    obtain ⟨t,b,m,g⟩ := ih
    rw [Function.iterate_succ_apply']
    have hv : s.2.1 / 3 ≤ a := (Nat.div_le_self _ _).trans b
    refine ⟨?_,hv,?_,small_grow hv g⟩
    · simp only [Front.step,t]; omega
    · have h' := (length_grow s.1 (s.2.1/3) s.2.2).trans (Nat.mul_le_mul_left 8 m)
      rw [pow_succ',Nat.mul_assoc 8]
      exact h'

theorem length_bound (r d a i : ℕ) (hi : i ≤ d) :
    (tape (Front.step^[i] (initial r a))).length ≤ budget (2*r*r) d a (8^d) := by
  let s := Front.step^[i] (initial r a)
  let t := 5*(2*r*r)+8*d
  obtain ⟨eq,hb,hl,hc⟩ := stages r a i
  have ht : s.1 ≤ t := eq.trans_le (by unfold t; omega)
  have length : s.2.2.length ≤ 8^d*(1+9*(2*r*r)) :=
    hl.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi) (by omega))
  have small (u) (hu : u ∈ s.2.2) : (encItem u).length ≤ 4*t+42*a+8 := by
    have hu' : Front.Small s.1 a u := hc u hu
    unfold Front.Small at hu'
    rw [length_encProd,length_encProd,length_encProd]
    simp only [encUnary_apply,List.length_replicate,encBool_apply,List.length_singleton]
    omega
  have hl := (length_encList_le encItem s.2.2 small).trans (Nat.mul_le_mul_right _ length)
  change (tape s).length ≤ 2*t+1 + (2*a+1 + 8^d*(1+9*(2*r*r)) * (2*(4*t+42*a+8)+1))
  rw [length_encProd,length_encProd]
  simp only [encUnary_apply,List.length_replicate]
  have hb' : s.2.1 ≤ a := hb
  omega

theorem poly_initial :
    ComputableInPolyTime (fun x : ℕ × ℕ => initial x.1 x.2)
      (encProd encUnary encUnary) tape := by
  have block := poly_blocks (fst encUnary encUnary)
  have unit := snd encUnary encUnary
  refine (const 0).prod (unit.prod ?_)
  apply mapWithInput block
  have a := unit.comp (fst _ (encProd encUnary encUnary))
  exact (const 0).prod ((const 1).prod ((unary_mul' (const 7) a).prod (const true)))

theorem poly_run :
    ComputableInPolyTime (fun x : Job => run x.1 (Nat.clog 3 x.2.1) x.2.2) encJob tape := by
  have r := fst encUnary (encProd encUnary encUnary)
  have last := snd encUnary (encProd encUnary encUnary)
  have d := (unary_clog_const 3).comp last.fst'
  have u := unary_mul' (unary_pow_clog_const last.fst' 3 3) last.snd'
  have n := unary_mul' (unary_mul' (const 2) r) r
  have size := Front.poly_budget.comp (n.prod last)
  exact ComputableInPolyTime.iterate d (poly_initial.comp (r.prod u)) poly_step
    (ComputableInPolyTime.polyBounded size) (fun x i hi => length_bound _ _ _ i hi)

end Tree

def trees (d b : ℕ) := (Tree.run d d b).2.2
def gridMiddle (d b T : ℕ) (l : List Job) := Wire.join (8*d) T (trees d b) l

variable {I : Type} {S : Prefix I} {l : List Job} {d b : ℕ}

theorem middle_ok (d : ℕ) (hb : 0 < b) (hs : Prints (job S) l) :
    Prints (job (Grid.middle (Grid.Block d) d b hb S)) (gridMiddle d b S.T l) := by
  have h := prints_join (Tree.spec d d hb).2.2 hs
  rw [(Grid.specification (Grid.Block d) d hb).time] at h
  exact h

theorem middle_stop (d : ℕ) (hb : 0 < b) (S : Prefix I) (w : Grid.Block d) :
    (Grid.middle (Grid.Block d) d b hb S).stop
      (Grid.middleParent (Grid.Block d) d hb S w).val = 1 := by
  let B := Grid.build (Grid.Block d) d b hb
  let j := (Grid.parent (Grid.Block d) d hb w).val
  have red : B.P.red j = true := Grid.parent_red _ _ hb _
  have no : ¬ B.P.Blue j := fun h => by have hfalse := h.2; simp [red] at hfalse
  change (if B.P.Blue j then _ else B.P.stop j) = 1
  rw [ite_eq_right no]
  exact Tree.root_stop d hb w

theorem poly_trees {α : Type} {e : α ↪ List Bool} {d b : α → ℕ}
    (hd : ComputableInPolyTime d e encUnary)
    (htree : ComputableInPolyTime (fun x => 3^d x) e encUnary)
    (hb : ComputableInPolyTime b e encUnary) :
    ComputableInPolyTime (fun x => trees (d x) (b x)) e (encList encItem) := by
  simpa only [trees,Function.comp_def,Nat.clog_pow 3 _ (by decide : 1 < 3)] using
    Tree.poly_run.snd'.snd'.comp (hd.prod (htree.prod hb))

theorem poly_gridMiddle {α : Type} {e : α ↪ List Bool} {d b T : α → ℕ} {l : α → List Job}
    (hd : ComputableInPolyTime d e encUnary)
    (htree : ComputableInPolyTime (fun x => 3^d x) e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hT : ComputableInPolyTime T e encUnary)
    (hl : ComputableInPolyTime l e (encList encJob)) :
    ComputableInPolyTime (fun x => gridMiddle (d x) (b x) (T x) (l x)) e (encList encJob) :=
  poly_join (unary_mul' (const 8) hd) hT (poly_trees hd htree hb) hl

end DSA.Hardness.Wire.Array
