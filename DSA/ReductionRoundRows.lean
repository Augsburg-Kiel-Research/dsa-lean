/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionRoundTape

/-!
# Integer heights on the multitape machine

Endpoints and the order of the nominal records are retained. The usual
row format stores the resulting integers as rationals with denominator
one. The integer format stores each height directly in binary.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Machine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev IntegerRow := ℚ × ℚ × ℕ
abbrev integerRowCode := encProd encRat (encProd encRat encNat)
abbrev roundInputCode := encProd encUnary dataCode

def roundRows (D : ℕ) (xs : List Row) : List Row :=
  xs.map fun r => (r.1,r.2.1,(integerHeight D r.2.2 : ℚ))

def integerRows (p : ℕ × Data) :=
  roundRows (degree p.1 p.2.1) p.2.2

def binaryRows (p : ℕ × Data) : List IntegerRow :=
  p.2.2.map fun r => (r.1,r.2.1,integerHeight (degree p.1 p.2.1) r.2.2)

variable {α : Type} {E : α ↪ Tape} {D : α → ℕ} {xs : α → List Row}

theorem roundRows_time (hd : ComputableInPolyTime D E encUnary)
    (hs : ComputableInPolyTime xs E (encList rowCode)) :
    ComputableInPolyTime (fun u => roundRows (D u) (xs u)) E (encList rowCode) := by
  unfold roundRows rowCode
  apply mapWithInput hs
  exact (snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod
    (rat_natCast.comp (integerHeight_time (hd.comp (fst _ _)) (snd _ _).snd'.snd')))

theorem integerRows_time :
    ComputableInPolyTime integerRows roundInputCode (encList rowCode) :=
  roundRows_time (degree_time (fst _ _) (snd _ _).fst') (snd _ _).snd'

theorem binaryRows_time :
    ComputableInPolyTime binaryRows roundInputCode (encList integerRowCode) := by
  have hd := degree_time (fst encUnary dataCode) (snd encUnary dataCode).fst'
  unfold binaryRows
  apply mapWithInput (snd encUnary dataCode).snd'
  exact (snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod
    (integerHeight_time (hd.comp (fst _ _)) (snd _ _).snd'.snd'))

theorem round_length (p : ℕ × Data) :
    (roundInputCode p).length = 2*p.1 + 1 + (dataCode p.2).length := by
  rw [roundInputCode,Cslib.Encoding.length_encProd,encUnary_apply,List.length_replicate]

theorem binaryRows_spec (p : ℕ × Data) :
    (binaryRows p).map (fun r => (r.1,r.2.1,(r.2.2 : ℚ))) = integerRows p := by
  rw [binaryRows,List.map_map]
  rfl

variable {n : ℕ} {ε : ℚ}

theorem roundRows_eq {D : ℕ} (hd : 1024 ≤ D) (X : Instance (Fin n)) :
    roundRows D (Machine.rows X) = Machine.rows ((grid D hd).rounded X) := by
  rw [roundRows,Machine.rows,List.map_ofFn]
  rfl

theorem integerRows_eq (hε : 0 < ε) (X : Instance (Fin n)) :
    integerRows (Rounding.accuracy ε,ε,Machine.rows X) =
      Machine.rows ((grid (Sweep.D (ε/8)) (precision_large hε)).rounded X) := by
  simp only [integerRows,degree_eq,roundRows_eq (precision_large hε)]

theorem binaryRows_eq (hε : 0 < ε) (X : Instance (Fin n)) :
    let G := grid (Sweep.D (ε/8)) (precision_large hε)
    binaryRows (Rounding.accuracy ε,ε,Machine.rows X) =
      List.ofFn (fun i => (X.start i,X.stop i,G.round (X.height i))) := by
  simp only [binaryRows,degree_eq,Machine.rows,List.map_ofFn]
  rfl

end DSA.Reduction
