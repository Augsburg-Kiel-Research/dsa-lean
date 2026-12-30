/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.QueueLinkTape

@[expose] public section

/-!
# Computing the monotone transversal

The output table stores the key, supplier, demand, and actual enlarged
record for every surviving demand. The omitted records are listed
separately. There is no iteration up to the binary argument Q.
-/

namespace DSA.Queue
open Machine Machine.Boxing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev designCode := encProd linksCode linkCode
abbrev CoverRecord := Link × Item
abbrev coverRecordCode := encProd linkCode itemCode

theorem prior_time : ComputableInPolyTime (fun p : Link × Link => prior p.1 p.2)
    (encProd linkCode linkCode) encBool := by
  have he := fst linkCode linkCode
  have hf := snd linkCode linkCode
  exact bool_and.comp ((decide_eq' he.fst' hf.fst').prod
    (rat_lt' hf.snd'.fst'.fst'.snd'.fst' he.snd'.snd'.fst'.snd'.fst'))

theorem left_time : ComputableInPolyTime (fun p : List Link × Link => left p.1 p.2)
    designCode encRat := by
  have ha := filterWith prior_time (snd linksCode linkCode) (fst _ _)
  have hs := (id' (encIn := linkCode)).snd'.fst'.fst'.fst'
  exact rat_listMaxD.comp ((hs.comp (snd _ _)).prod ((ComputableInPolyTime.map hs).comp ha))

theorem earlier_time : ComputableInPolyTime
    (fun p : (List Link × Link) × Link => earlier p.1.1 p.1.2 p.2)
    (encProd designCode linkCode) encBool := by
  have he := fst designCode linkCode
  have hf := snd designCode linkCode
  exact bool_and.comp ((decide_eq' he.snd'.fst' hf.fst').prod
    (rat_lt' (left_time.comp (he.fst'.prod hf)) (left_time.comp he)))

theorem right_time : ComputableInPolyTime (fun p : List Link × Link => right p.1 p.2)
    designCode encRat := by
  have ha := filterWith earlier_time id' (fst linksCode linkCode)
  have hs := (id' (encIn := linkCode)).snd'.snd'.fst'.snd'.fst'
  exact rat_listMaxD.comp ((hs.comp (snd _ _)).prod ((ComputableInPolyTime.map hs).comp ha))

theorem enlarged_time : ComputableInPolyTime (fun p : List Link × Link => enlarged p.1 p.2)
    designCode itemCode := by
  have ht := (snd linksCode linkCode).snd'.snd'
  exact (left_time.prod (right_time.prod ht.fst'.snd'.snd')).prod ht.snd'

def records (es : List Link) := es.map fun e => (e,enlarged es e)

def solve (p : Chain × ℕ) := (records (links p.1 p.2),lost p.1 p.2)

theorem solve_time : ComputableInPolyTime solve dataCode
    (encProd (encList coverRecordCode) chainCode) :=
  ((mapWith ((snd linksCode linkCode).prod enlarged_time) links_time links_time).prod lost_time).of_enc_eq fun _ => rfl

theorem solve_cover {xs : Chain} {Q : ℕ} (hx : xs.Nodup) (hQ : 0 < Q) :
    ∃ (es : List Link) (om : Chain), solve (xs,Q) = (records es,om) ∧ Cover xs Q es om :=
  ⟨_,_,rfl,cover hx hQ⟩

end DSA.Queue
