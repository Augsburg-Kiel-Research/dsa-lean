/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepTapeSim
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

@[expose] public section

/-!
# Preparing arrivals and reading back the sweep

The padded input lists each object only once, together with all of its
address choices. The machine sorts these records, forms the future lists
and returns labeled choice codes. The empty table signals rejection.
-/

namespace DSA.Machine.SweepTape
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Bundle := Item × List Place
abbrev Raw := Limits × List Bundle
abbrev Output := List (List (ℕ × ℕ))

abbrev bundleCode := encProd itemCode (encList placeCode)
abbrev rawCode := encProd limitsCode (encList bundleCode)
abbrev answerCode := encList (encList (encProd encUnary encUnary))

def sort (xs : List Bundle) := xs.mergeSort fun u v => decide (u.1.2.1 ≤ v.1.2.1)

def prepareEvent (xs : List Bundle) (z : Bundle × ℕ) : Event :=
  (z.1.2.map (Prod.mk z.1.1),(xs.drop (z.2+1)).map Prod.fst)

def schedule (xs : List Bundle) : List Event := xs.zipIdx.map (prepareEvent xs)

def compile (p : Raw) : Input := (p.1,schedule (sort p.2))

def addresses (w : Witness) : List (ℕ × ℕ) := w.map fun e => (e.1.1,e.2.1)

def evaluate (p : Raw) : Output := (run (compile p)).map addresses

theorem sort_time : ComputableInPolyTime sort (encList bundleCode) (encList bundleCode) := by
  refine mergeSortWithInput (r := fun (_ : List Bundle) u v => u.1.2.1 ≤ v.1.2.1)
    id' ?_ (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)
  unfold encCapturedComparison bundleCode itemCode rowCode
  fun_prop

theorem prepare_time : ComputableInPolyTime
    (fun p : List Bundle × Bundle × ℕ => prepareEvent p.1 p.2)
    (encProd (encList bundleCode) (encProd bundleCode encUnary)) eventCode := by
  unfold prepareEvent
  fun_prop

theorem schedule_time : ComputableInPolyTime schedule (encList bundleCode) (encList eventCode) :=
  mapWith prepare_time id' (zipIdx bundleCode)

theorem compile_time : ComputableInPolyTime compile rawCode inputCode :=
  (fst _ _).prod (schedule_time.comp (sort_time.comp (snd _ _)))

theorem addresses_time : ComputableInPolyTime addresses witnessCode
    (encList (encProd encUnary encUnary)) := by
  unfold addresses
  fun_prop

theorem evaluate_time : ComputableInPolyTime evaluate rawCode answerCode :=
  (ComputableInPolyTime.map addresses_time).comp (run_time.comp compile_time)

variable {n m : ℕ} (X : Instance (Fin n)) (G : Sweep.Layout (Fin n) m) (cap : ℕ)

def bundle (i : Fin n) : Bundle :=
  (item X i,(candidates X G cap i).map Prod.snd)

def raw (pad : ℕ) (ids : List (Fin n)) : Raw := ((pad,bounds G),ids.map (bundle X G cap))

theorem schedule_cons (u : Bundle) (xs : List Bundle) :
    schedule (u :: xs) = (u.2.map (Prod.mk u.1),xs.map Prod.fst) :: schedule xs := by
  rw [schedule,List.zipIdx_cons,List.map_cons,List.zipIdx_succ,List.map_map]
  rfl

theorem schedule_eq (ids : List (Fin n)) :
    schedule (ids.map (bundle X G cap)) = events X G cap ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [List.map_cons,schedule_cons,events,ih]
    simp only [bundle,candidates,List.map_map,Function.comp_def,entry]
    rfl

theorem compile_eq (pad : ℕ) (ids : List (Fin n)) :
    compile (raw X G cap pad ids) = program X G cap pad ids := by
  have he : sort (ids.map (bundle X G cap)) =
      (X.arrivals ids).map (bundle X G cap) := by
    unfold sort Instance.arrivals
    apply Eq.symm
    apply List.map_mergeSort
    intros; rfl
  simp only [compile,raw,he,schedule_eq,program]

theorem addresses_witness (ids : List (Fin n)) (x : Fin n → ℕ) :
    addresses (witness X G cap ids x) = ids.map fun i => (i.val,x i) := by
  simp only [addresses,witness,List.map_map]
  rfl

theorem evaluate_eq {ids : List (Fin n)} {K pad : ℕ} (hn : ids.Nodup)
    (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad) :
    (evaluate (raw X G cap pad ids)).head? =
      (Sweep.assign X (G.rules X) cap ids).map
        (fun x => (X.arrivals ids).reverse.map fun i => (i.val,x i)) := by
  rw [evaluate,compile_eq,List.head?_map,result_eq X G cap hn hk hp,Option.map_map]
  simp only [Function.comp_def,addresses_witness]

theorem evaluate_accepts {ids : List (Fin n)} {K pad : ℕ} (hn : ids.Nodup)
    (hall : ∀ i, i ∈ ids) (hk : ∀ t, (X.live t).card ≤ K) (hp : (cap+1)^K ≤ pad) :
    (∃ w, (evaluate (raw X G cap pad ids)).head? = some w) ↔
      ∃ x, G.Admissible X cap x := by
  rw [evaluate_eq X G cap hn hk hp,← G.search_iff X cap hn hall]
  simp [Option.map_eq_some_iff]

def placeDecoder : Decoder placeCode :=
  Decoder.unary.pair (Decoder.bool.pair (Decoder.rat.pair (Decoder.rat.pair Decoder.unary)))

def bundleDecoder : Decoder bundleCode :=
  (Decoder.unary.pair rowDecoder).pair placeDecoder.list

def rawDecoder : Decoder rawCode :=
  (Decoder.unary.pair (Decoder.unary.pair Decoder.rat).list).pair bundleDecoder.list

def solve (w : Tape) := answerCode (evaluate (rawDecoder.decode w))

theorem solve_time : ComputableInPolyTime solve encBits encBits :=
  (evaluate_time.comp rawDecoder.computableInPolyTime).of_enc_eq (fun _ => rfl)

theorem solve_tidy (param : Tape → ℕ) : EPTASCost param solve := of_polyTime param solve_time

theorem solve_eq (p : Raw) : solve (rawCode p) = answerCode (evaluate p) := by
  rw [solve,rawDecoder.decode_enc]

end DSA.Machine.SweepTape
