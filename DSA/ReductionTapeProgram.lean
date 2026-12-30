/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReductionTapeTransfer

/-!
# Constructing and recovering the integer instance

The machine normalizes by the peak and groups the tiny records once.
During recovery it recomputes the same catalog from the input. No
catalog or normalization data need to be supplied with the solution.
-/

@[expose] public section

namespace DSA.Reduction

open Parameters Machine Machine.SweepTape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def normalizeRows (xs : List Row) : List Row :=
  xs.map fun r => (r.1,r.2.1,(Machine.peak xs)⁻¹ * r.2.2)

def degreeOf (p : Source) := Reduction.degree p.1 p.2.1

def catalogOf (g : TinySolver) (p : Source) : Packet :=
  SweepTape.assemble g (tau (degreeOf p),normalizeRows p.2.2)

def construct (g : TinySolver) : Construction :=
  fun p => roundRows (degreeOf p) (catalogOf g p).1

def restore (g : TinySolver) : Recovery :=
  fun q => unpack (Machine.peak q.1.2.2) (tau (degreeOf q.1)) (catalogOf g q.1).2
    (scaleAddresses (tiny (degreeOf q.1) / degreeOf q.1) q.2)

theorem normalizeRows_time :
    ComputableInPolyTime normalizeRows (encList rowCode) (encList rowCode) := by
  unfold normalizeRows
  apply mapWithInput id'
  exact (snd _ _).fst'.prod ((snd _ _).snd'.fst'.prod
    (rat_mul' ((rat_inv.comp peak_time).comp (fst _ _)) (snd _ _).snd'.snd'))

theorem degreeOf_time : ComputableInPolyTime degreeOf roundInputCode encUnary :=
  Reduction.degree_time (fst _ _) (snd _ _).fst'

variable {g : TinySolver}

theorem catalogOf_time (ht : ComputableInPolyTime g tinyCode (encList blockCode)) :
    ComputableInPolyTime (catalogOf g) roundInputCode packetCode :=
  (assemble_time ht).comp ((tau_time degreeOf_time).prod
    (normalizeRows_time.comp (snd _ _).snd'))

theorem construct_time (ht : ComputableInPolyTime g tinyCode (encList blockCode)) :
    ComputableInPolyTime (construct g) roundInputCode (encList rowCode) :=
  roundRows_time degreeOf_time (catalogOf_time ht).fst'

theorem restore_time (ht : ComputableInPolyTime g tinyCode (encList blockCode)) :
    ComputableInPolyTime (restore g) recoveryCode outputCode :=
  unpack_time (peak_time.comp (fst _ _).snd'.snd')
    ((tau_time degreeOf_time).comp (fst _ _)) ((catalogOf_time ht).snd'.comp (fst _ _))
    (scaleAddresses_time ((unit_time degreeOf_time).comp (fst _ _)) (snd _ _))

variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ} {P : Projection n}

theorem degree_request (X : Instance (Fin n)) (ε : ℚ) :
    degreeOf (request X ε) = Sweep.D (ε/8) := degree_eq ε

theorem normalizeRows_eq [Nonempty (Fin n)] (X : Instance (Fin n)) :
    normalizeRows (Machine.rows X) = Machine.rows (inPeakUnits X) := by
  rw [normalizeRows,Machine.peak_eq,Machine.rows,List.map_ofFn]
  rfl

theorem catalogOf_spec [Nonempty (Fin n)] (hg : TinySpec g) (hm : NominalComparison)
    (X : Instance (Fin n)) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ P : Projection n, catalogOf g (request X ε) = P.packet ∧
      PacketSpec (inPeakUnits X) ε P := by
  rw [catalogOf,degree_request]
  change ∃ P : Projection n,
    SweepTape.assemble g (tau (Sweep.D (ε/8)),normalizeRows (Machine.rows X)) = P.packet ∧ _
  rw [normalizeRows_eq]
  exact assemble_spec hg hm hε h1 (normalized_peak X)

theorem construct_eq (hε : 0 < ε) (hc : catalogOf g (request X ε) = P.packet) :
    construct g (request X ε) =
      Machine.rows ((grid (Sweep.D (ε/8)) (precision_large hε)).rounded P.Z) := by
  rw [construct,degree_request,hc]
  exact roundRows_eq (precision_large hε) P.Z

theorem restore_eq (hc : catalogOf g (request X ε) = P.packet) (y : Fin P.m → ℚ) :
    restore g (request X ε,List.ofFn y) =
      List.ofFn (rationalExpansion X.peak P (Sweep.D (ε/8)) y) := by
  simp only [restore,degree_request,hc,scaleAddresses,List.map_ofFn]
  change unpack (Machine.peak (Machine.rows X)) _ _ _ = _
  rw [Machine.peak_eq,unpack_eq]
  rfl

end DSA.Reduction
