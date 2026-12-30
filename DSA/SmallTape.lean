/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallUnit
public import DSA.BoxMachineUnit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

/-!
# Machine operations on a single ledger

Vacancies use unary capacities. The sorting and strip subroutines use
binary parameters, including the accuracy of the current band.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)

def pairCode := encProd itemCode itemCode
def ledgerCode := encList pairCode

def encLedger {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) (a : Ledger ι) : Ledger Item :=
  a.map (Prod.map (item X tag) (item X tag))

theorem jobs_time : ComputableInPolyTime (@Box.Fine.jobs Item) ledgerCode (encList itemCode) :=
  ComputableInPolyTime.map (fst itemCode itemCode)

theorem names_time : ComputableInPolyTime (@Box.Fine.names Item) ledgerCode (encList itemCode) :=
  ComputableInPolyTime.map (snd itemCode itemCode)

theorem named_time : ComputableInPolyTime (@Box.Fine.named Item) (encList itemCode) ledgerCode := by
  have hi := snd (encList itemCode) itemCode
  exact mapWith (hi.prod (listHeadDWithInput (fst _ _) hi)) id' id'

theorem opened_time : ComputableInPolyTime (@Box.Fine.opened Item) boxesCode ledgerCode :=
  flatMapWith (named_time.comp (snd encBool _)) (const false) id'

theorem vacant_time : ComputableInPolyTime
    (fun p : ℕ × List Item => Box.Fine.vacant p.1 p.2)
    (encProd encUnary (encList itemCode)) (encList itemCode) := by
  have hi := snd (encProd encUnary (encList itemCode)) itemCode
  have hp := fst (encProd encUnary (encList itemCode)) itemCode
  have hn := countWithInput hp.snd' hi
  exact flatMapWith (replicate (unary_sub' hp.fst' hn) hi) id' (dedup (snd _ _))

def limit (p : Params) := 2 * Box.Fine.allowance p.1 p.2

theorem allowance_time : ComputableInPolyTime
    (fun p : Params => Box.Fine.allowance p.1 p.2) paramsCode encNat :=
  binary_mul' (const 4) binary_mul

theorem limit_time : ComputableInPolyTime limit paramsCode encNat :=
  binary_mul' (const 2) allowance_time

abbrev FillData := StripInput × List Item
def fillCode := encProd (batchCode itemCode) (encList itemCode)

def fill (p : FillData) : Ledger Item :=
  let b := p.1.1.1
  let s := p.1.1.2
  let r := p.2
  let k := min (Box.Fine.allowance b s) (r.length/2)
  let ys := sort true p.1.2
  let zs := sort false (ys.drop k)
  (ys.take k ++ zs.take k).zip r ++ Box.Fine.opened (strips ((b,s),zs.drop k))

theorem fill_time : ComputableInPolyTime fill fillCode ledgerCode := by
  have p := id' (encIn := fillCode)
  have hr := p.snd'
  have hp := p.fst'.fst'
  have hk := binary_min' (allowance_time.comp hp) (unary_to_binary.comp
    (unary_div' ((length itemCode).comp hr) (const 2)))
  have hy := sort_time.comp ((const true).prod p.fst'.snd')
  have hz := sort_time.comp ((const false).prod (drop_time hy hk))
  have hs := (listAppend _).comp ((take_time hy hk).prod (take_time hz hk))
  have ha := (zip itemCode itemCode).comp (hs.prod hr)
  have hg := strips_time.comp (hp.prod (drop_time hz hk))
  exact (listAppend pairCode).comp (ha.prod (opened_time.comp hg))

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {b : ℕ}

theorem encLedger_append (a d : Ledger ι) :
    encLedger X tag (a++d) = encLedger X tag a ++ encLedger X tag d := List.map_append

theorem encLedger_named (l : List ι) :
    Box.Fine.named (l.map (item X tag)) = encLedger X tag (Box.Fine.named l) := by
  cases l <;> simp [Box.Fine.named,encLedger,List.map_map,Function.comp_def]

theorem encLedger_opened (gs : List (List ι)) :
    Box.Fine.opened (gs.map (List.map (item X tag))) = encLedger X tag (Box.Fine.opened gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [Box.Fine.opened,List.map_cons,List.flatMap_cons,encLedger_append,encLedger_named]
    exact congrArg (_ ++ ·) ih

theorem encLedger_zip (l r : List ι) :
    (l.map (item X tag)).zip (r.map (item X tag)) = encLedger X tag (l.zip r) := by
  induction l generalizing r with
  | nil => simp [encLedger]
  | cons i l ih =>
    cases r with
    | nil => simp [encLedger]
    | cons j r => exact congrArg ((item X tag i,item X tag j) :: ·) (ih r)

theorem fill_spec (hb : 0 < b) (s : ℕ) (r xs : List ι) :
    fill (((b,s),xs.map (item X tag)),r.map (item X tag)) =
      encLedger X tag (Box.Fine.fill X b s r xs) := by
  unfold fill
  dsimp only
  rw [List.length_map,sort_item,← List.map_drop,sort_item,← List.map_take,← List.map_take,
    ← List.map_drop,strips,advance_item X tag hb,List.length_map,List.nil_append,encLedger_opened]
  unfold Box.Fine.fill Box.Fine.save Box.Fine.batchesOf Box.Fine.tail
  rw [encLedger_append,← List.map_append]
  congr 1
  exact encLedger_zip X tag _ _

end DSA.Machine.Boxing.Fine
