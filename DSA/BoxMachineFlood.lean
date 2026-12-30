/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxMachinePack
public import DSA.SweepWeightedExtend
public import DSA.SweepCatalog

@[expose] public section

/-!
# Computing temporal components of auxiliary rows

Start with an empty set. A scan selects a distinguished record and
all records overlapping a previously selected record of the same row.
Every strict increase adds a record. The selected list stays a
subsequence of the source on every scan, even for malformed inputs.
-/

namespace DSA.Machine.Boxing.Aux
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Search := List Entry × Entry
abbrev searchCode := encProd (encList entryCode) entryCode

def adjacent (j k : Entry) := decide (k.2 = j.2) && meet k.1 j.1

def marked (seed : Entry) (seen : List Entry) (j : Entry) :=
  decide (j = seed) || seen.any (adjacent j)

def scan (p : Search) (seen : List Entry) (_ : Bool) :=
  p.1.filter (marked p.2 seen)

def visit (p : Search) (n : ℕ) :=
  (List.replicate n false).foldl (scan p) []

def flood (p : Search) := visit p (p.1.length + 1)

def group (p : Search) := (flood p).map Prod.fst

def allGroups (es : List Entry) := (es.map (fun e => group (es,e))).dedup

theorem adjacent_time : ComputableInPolyTime (fun p : Entry × Entry => adjacent p.1 p.2)
    (encProd entryCode entryCode) encBool := by
  have hj := fst entryCode entryCode
  have hk := snd entryCode entryCode
  exact bool_and.comp ((decide_eq' hk.snd' hj.snd').prod (meet_time.comp (hk.fst'.prod hj.fst')))

theorem marked_time : ComputableInPolyTime
    (fun p : (Entry × List Entry) × Entry => marked p.1.1 p.1.2 p.2)
    (encProd (encProd entryCode (encList entryCode)) entryCode) encBool := by
  have hp := fst (encProd entryCode (encList entryCode)) entryCode
  exact bool_or.comp ((decide_eq' (snd _ _) hp.fst').prod (anyWith adjacent_time (snd _ _) hp.snd'))

theorem scan_time : ComputableInPolyTime
    (fun p : (Search × List Entry) × Bool => scan p.1.1 p.1.2 p.2)
    (encProd (encProd searchCode (encList entryCode)) encBool) (encList entryCode) := by
  have hp := fst (encProd searchCode (encList entryCode)) encBool
  exact filterWith marked_time (hp.fst'.snd'.prod hp.snd') hp.fst'.fst'

theorem flood_time : ComputableInPolyTime flood searchCode (encList entryCode) := by
  have hl := unary_succ.comp ((length entryCode).comp (fst (encList entryCode) entryCode))
  have hs : PolyBounded (fun p => (searchCode p).length) (fun p => (searchCode p).length) :=
    PolyBounded.self
  let inv := fun (p : Search) (_ : List Bool) (xs : List Entry) => xs.Sublist p.1
  refine (foldlWith_spec (step := scan) id' (replicate hl (const (encOut := encBool) false))
    (const []) scan_time inv (fun _ => List.nil_sublist _) (fun _ _ _ _ _ _ =>
      List.filter_sublist) hs ?_).1
  intro p done xs _ h
  apply (Stack.sublist_size entryCode h).trans
  rw [searchCode,length_encProd]
  unfold Stack.bits
  omega

theorem group_time : ComputableInPolyTime group searchCode (encList itemCode) :=
  (ComputableInPolyTime.map (fst itemCode encUnary)).comp flood_time

theorem allGroups_time : ComputableInPolyTime allGroups (encList entryCode) boxesCode :=
  dedup (mapWith group_time id' id')

theorem visit_succ (p : Search) (n : ℕ) :
    visit p (n+1) = p.1.filter (marked p.2 (visit p n)) := by
  rw [visit,List.replicate_succ',List.foldl_append]
  rfl

theorem extend_mono {p : Search} {xs ys : List Entry} (h : xs ⊆ ys) :
    p.1.filter (marked p.2 xs) ⊆ p.1.filter (marked p.2 ys) := by
  intro a ha
  obtain ⟨hm,he⟩ := List.mem_filter.mp ha
  refine List.mem_filter.mpr ⟨hm,?_⟩
  simp only [marked,Bool.or_eq_true,List.any_eq_true] at he ⊢
  exact he.imp_right fun ⟨b,hb,h'⟩ => ⟨b,h hb,h'⟩

theorem visit_mono (p : Search) (n : ℕ) : visit p n ⊆ visit p (n+1) := by
  induction n with
  | zero => exact List.nil_subset _
  | succ n ih =>
    have hh := extend_mono (p := p) ih
    rw [← visit_succ,← visit_succ] at hh
    exact hh

theorem stable_or_large (p : Search) (n : ℕ) :
    visit p (n+1) ⊆ visit p n ∨ n ≤ (visit p n).toFinset.card := by
  induction n with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ n ih =>
    by_cases hf : visit p (n+1) ⊆ visit p n
    · left
      have hh := extend_mono (p := p) hf
      rw [← visit_succ,← visit_succ] at hh
      exact hh
    · right
      have hn := ih.resolve_left hf
      have hlt : (visit p n).toFinset ⊂ (visit p (n+1)).toFinset := by
        exact ⟨fun _ h => List.mem_toFinset.mpr (visit_mono p n (List.mem_toFinset.mp h)),
          fun h => hf (fun _ hm => List.mem_toFinset.mp (h (List.mem_toFinset.mpr hm)))⟩
      exact hn.trans_lt (Finset.card_lt_card hlt)

theorem closed (p : Search) : p.1.filter (marked p.2 (flood p)) ⊆ flood p := by
  unfold flood
  rw [← visit_succ]
  apply (stable_or_large p (p.1.length+1)).resolve_right
  rw [visit_succ]
  exact Nat.not_succ_le_self _ ∘ fun h => h.trans
    ((List.toFinset_card_le _).trans (List.length_filter_le _ _))

end DSA.Machine.Boxing.Aux
