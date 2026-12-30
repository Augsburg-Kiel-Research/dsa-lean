/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepPackTape
public import DSA.SweepNormalizeTape

@[expose] public section

/-!
# One complete trial from the list of normalized requests

The compression procedure supplies object triples and one pair per
input row, giving its object index and its internal offset in normalized
units. The outer computation restores the original scale.
-/
namespace DSA.Machine.SweepTape

open DSA.Parameters DSA.Parameters.Trial
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Packet := List Row × List Bound
abbrev Compressor := Data → Packet
abbrev packetCode := encProd (encList rowCode) (encList boundCode)

def unpack (s τ : ℚ) (owners : List Bound) (y : List ℚ) :=
  owners.map fun b => (s*(1+τ))*y.getD b.1 0 + s*b.2

def once (f : LocalSolver) (g : Compressor) (p : InputRows) (H : ℚ) : List (List ℚ) :=
  let τ := tauAt p.1 p.2.1
  let q := g (τ,normalize p.1 p.2.1 H p.2.2)
  (packRows f (p.1,p.2.1,q.1)).map (unpack (scale p.2.1 H) τ q.2)

variable {α : Type} {E : α ↪ Tape} {s τ : α → ℚ} {bs : α → List Bound} {ys : α → List ℚ}
    {f : LocalSolver} {g : Compressor}

theorem unpack_time (hs : ComputableInPolyTime s E encRat)
    (ht : ComputableInPolyTime τ E encRat)
    (hb : ComputableInPolyTime bs E (encList boundCode))
    (hy : ComputableInPolyTime ys E outputCode) :
    ComputableInPolyTime (fun u => unpack (s u) (τ u) (bs u) (ys u)) E outputCode := by
  unfold unpack
  apply mapWithInput hb
  exact rat_add' (rat_mul' ((rat_mul' hs (rat_add' (const 1) ht)).comp (fst _ _))
    (listGetD_dyn (hy.comp (fst _ _)) (snd _ _).fst' (const 0)))
    (rat_mul' (hs.comp (fst _ _)) (snd _ _).snd')

theorem once_time (hf : ComputableInPolyTime f localCode (encList boundCode))
    (hg : ComputableInPolyTime g dataCode packetCode) :
    ComputableInPolyTime (fun q : InputRows × ℚ => once f g q.1 q.2)
      (encProd inputRowsCode encRat) (encList outputCode) := by
  have hp := (fst inputRowsCode encRat).fst'
  have hd := (fst inputRowsCode encRat).snd'.fst'
  have ht := tauAt_time hp hd
  have hq := hg.comp (ht.prod (normalize_time hp hd (snd _ _) (fst _ _).snd'.snd'))
  have hy := (packRows_time hf).comp (hp.prod (hd.prod hq.fst'))
  unfold once
  apply mapWithInput hy
  exact unpack_time ((scale_time hd (snd _ _)).comp (fst _ _)) (ht.comp (fst _ _))
    (hq.snd'.comp (fst _ _)) (snd _ _)

structure Projection (n : ℕ) where
  m : ℕ
  Z : Instance (Fin m)
  owner : Fin n → Fin m
  offset : Fin n → ℚ

variable {n : ℕ} {X : Instance (Fin n)} {ε H : ℚ}

def Projection.packet (P : Projection n) : Packet :=
  (rows P.Z,List.ofFn fun i => ((P.owner i).val,P.offset i))

noncomputable def Projection.trial (P : Projection n) (hε : 0 < ε) (H : ℚ) : Sweep.Trial (Fin n) :=
  Address.trial P.Z P.owner (fun i => scale (Sweep.D ε) H * P.offset i)
    (Box.Algorithm.smallPack P.Z (error (Sweep.D ε))) (degree_large hε)

/-- The compression interface is independent of the comparison allocation.
The latter only gives the final implication in the prepared-trial contract. -/
def CompressionSpec (g : Compressor) : Prop :=
  ∀ {n : ℕ} (X : Instance (Fin n)) {ε : ℚ} (hε : 0 < ε) (_ : ε ≤ 1) (H : ℚ)
    (T : Parameters.Trial X (Sweep.D ε) H), ∃ P : Projection n,
    g (tau (Sweep.D ε),rows T.rounded) = P.packet ∧ T.Prepared (P.trial hε H)

theorem unpack_eq (P : Projection n) (s τ : ℚ) (y : Fin P.m → ℚ) :
    unpack s τ P.packet.2 (List.ofFn y) =
      List.ofFn (Sweep.expand (s*(1+τ)) P.owner (fun i => s*P.offset i) y) := by
  rw [unpack,Projection.packet,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [List.getD_eq_getElem?_getD,List.getElem?_ofFn,Sweep.expand]

theorem once_eq (hf : LocalSpec f) {hε : 0 < ε} {T : Parameters.Trial X (Sweep.D ε) H}
    {P : Projection n} (hg : g (tau (Sweep.D ε),rows T.rounded) = P.packet)
    (hp : T.Prepared (P.trial hε H)) :
    once f g (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,rows X) H =
      (((P.trial hε H).execute ε (error (Sweep.D ε)) (tau (Sweep.D ε)) H).map
        (fun v => List.ofFn v.2)).toList := by
  have hl : ∀ t, (P.Z.live t).card ≤ activeBound (Sweep.D ε) := hp.live
  simp only [once,tauAt_eq (allowance hε),normalize_eq (allowance hε) T,hg]
  change (packRows f (Padding.pad searchExponent (Rounding.accuracy ε),Sweep.D ε,rows P.Z)).map
    (unpack (scale (Sweep.D ε) H) (tau (Sweep.D ε)) P.packet.2) = _
  rw [packRows_spec hf hε hl,Sweep.Trial.execute]
  change _ = (((plan hε P.Z).map _).map _).toList
  cases plan hε P.Z with
  | none => rfl
  | some x =>
    simp only [Option.map_some,Option.toList_some,List.map_cons,List.map_nil,unpack_eq]
    rfl

end DSA.Machine.SweepTape
