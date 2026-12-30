/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepCohorts
public import DSA.BoxMachineMarks

@[expose] public section

/-!
# Weighted changes at inherited endpoints, on the request support

Each moving inherited record contributes its unique possible endpoint and
its height. The level test keeps the first time at which each positive
integer level is attained. Repeated times are removed before sorting.
-/
namespace DSA.Machine.Tiny

open DSA.Box DSA.Box.Auxiliary DSA.Box.Algorithm Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

abbrev Event := ℚ × ℚ
abbrev Data := ℚ × List Event
abbrev Step := ℚ × Boxing.Call
abbrev eventCode := encProd encRat encRat
abbrev dataCode := encProd encRat (encList eventCode)
abbrev stepCode := encProd encRat Boxing.callCode

def endpoint (xs : List Boxing.Item) (a : Boxing.Entry) : Event :=
  (if xs.all fun j => decide (a.1.1.1 ≤ j.1.1) then a.1.1.2.1 else a.1.1.1,a.1.1.2.2)

def events (p : Boxing.Call) := (Boxing.moving p).map (endpoint p.2)

def attained (p : Data) (t : ℚ) :=
  ⌊(((p.2.filter fun x => decide (x.1 ≤ t)).map Prod.snd).sum) / p.1⌋₊

def select (p : Data) (t : ℚ) :=
  decide (0 < attained p t) && p.2.all fun e =>
    !decide (attained p e.1 = attained p t) || decide (t ≤ e.1)

def marks (p : Step) (u : ℚ) :=
  let v := events p.2
  Boxing.ordered (u :: ((v.map Prod.fst).filter (select (p.1,v))))

theorem endpoint_time : ComputableInPolyTime
    (fun p : List Boxing.Item × Boxing.Entry => endpoint p.1 p.2)
    (encProd (encList Boxing.itemCode) Boxing.entryCode) eventCode := by
  have ha := (snd (encList Boxing.itemCode) Boxing.entryCode).fst'.fst'
  have he : ComputableInPolyTime (fun q : ℚ × Boxing.Item => decide (q.1 ≤ q.2.1.1))
      (encProd encRat Boxing.itemCode) encBool := rat_le' (fst _ _) (snd _ _).fst'.fst'
  exact ((allWith he ha.fst' (fst _ _)).ite ha.snd'.fst' ha.fst').prod ha.snd'.snd'

theorem events_time : ComputableInPolyTime events Boxing.callCode (encList eventCode) :=
  mapWith endpoint_time (snd _ _) Boxing.moving_time

theorem attained_time : ComputableInPolyTime (fun p : Data × ℚ => attained p.1 p.2)
    (encProd dataCode encRat) encNat := by
  have he : ComputableInPolyTime (fun q : ℚ × Event => decide (q.2.1 ≤ q.1))
      (encProd encRat eventCode) encBool := rat_le' (snd _ _).fst' (fst _ _)
  have hl := filterWith he (snd dataCode encRat) (fst _ _).snd'
  have hf := Boxing.floor_time.comp (rat_div' (rat_sum.comp
    ((ComputableInPolyTime.map (snd _ _)).comp hl)) (fst _ _).fst')
  exact hf.of_enc_eq fun _ => rfl

theorem select_time : ComputableInPolyTime (fun p : Data × ℚ => select p.1 p.2)
    (encProd dataCode encRat) encBool := by
  have hp := fst (encProd dataCode encRat) eventCode
  have hj := attained_time.comp (hp.fst'.prod (snd _ _).fst')
  have hi := attained_time.comp hp
  have h := bool_or.comp ((bool_not.comp (decide_eq' hj hi)).prod
    (rat_le' hp.snd' (snd _ _).fst'))
  have he := bool_and.comp ((binary_lt' (const 0) attained_time).prod
    (allWith h id' (fst _ _).snd'))
  exact he.of_enc_eq fun _ => rfl

theorem marks_time : ComputableInPolyTime (fun p : Step × ℚ => marks p.1 p.2)
    (encProd stepCode encRat) (encList encRat) := by
  have hv := events_time.comp (fst stepCode encRat).snd'
  have hl := (ComputableInPolyTime.map (fst encRat encRat)).comp hv
  exact Boxing.ordered_time.comp (cons' (snd _ _)
    (filterWith select_time ((fst _ _).fst'.prod hv) hl))

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) (as xs : List ι) (f : ι → ℕ)

theorem endpoint_eq (i : ι) : endpoint (xs.map (Boxing.item X tag)) (Boxing.item X tag i,f i) =
    (boundary X (support X xs) i,X.height i) := by
  classical
  have he : (∀ j ∈ xs, X.start i ≤ X.start j) ↔ ∀ t, support X xs t → X.start i ≤ t := by
    refine ⟨?_,fun h j hj => h _ ⟨j,hj,X.active_start j⟩⟩
    rintro h t ⟨j,hj,ha⟩
    exact (h j hj).trans ha.1
  unfold endpoint boundary
  split
  · rename_i h
    have hh := he.mp (fun j hj => of_decide_eq_true
      (List.all_eq_true.mp h _ (List.mem_map_of_mem hj)))
    rw [ite_eq_left hh]
    rfl
  · rename_i h
    have hh : ¬ ∀ t, support X xs t → X.start i ≤ t := by
      intro hx
      apply h
      rw [List.all_eq_true]
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact decide_eq_true ((he.mpr hx) _ hj)
    rw [ite_eq_right hh]
    rfl

variable [DecidableEq ι]

theorem events_eq (hn : as.Nodup) :
    ∃ ys : List ι, ys.Nodup ∧ ys.toFinset = changing X as.toFinset (support X xs) ∧
      events (Boxing.call X tag as xs f) = ys.map fun i =>
        (boundary X (support X xs) i,X.height i) := by
  let ys := (as.filter (fun i => xs.any fun j => decide (X.Meet i j))).filter
    (fun i => xs.any fun j => decide (X.start j < X.start i ∨ X.stop i < X.stop j))
  refine ⟨ys,(hn.filter _).filter _,?_,?_⟩
  · rw [← varying_eq]
    unfold ys
    rw [List.toFinset_filter,List.toFinset_filter]
    rfl
  · have he : Boxing.moving (Boxing.call X tag as xs f) =
        ys.map (fun i => (Boxing.item X tag i,f i)) := by
      rw [Boxing.moving,Boxing.touched_eq,List.filter_map]
      apply congrArg (List.map _)
      apply List.filter_congr
      intro i _
      simp [Boxing.call,Boxing.changes,Boxing.item,List.any_map,Function.comp_def]
      rfl
    rw [events,he,List.map_map]
    exact List.map_congr_left (fun i _ => endpoint_eq X tag xs f i)

theorem levels (τ : ℚ) (b : ι → ℚ) {ys : List ι} (hn : ys.Nodup) (t : ℚ) :
    attained (τ,ys.map fun i => (b i,X.height i)) t = level X ys.toFinset b τ t := by
  rw [attained,List.filter_map,List.map_map,Auxiliary.level,massAt,through]
  rw [← List.sum_toFinset _ (hn.filter _),List.toFinset_filter]
  simp

theorem marked (τ u : ℚ) (hn : as.Nodup) :
    marks (τ,Boxing.call X tag as xs f) u =
      (insert u (changeMarks X as.toFinset (support X xs) τ)).sort := by
  obtain ⟨ys,hy,hv,he⟩ := events_eq X tag as xs f hn
  simp only [marks,he,Boxing.ordered_eq,List.toFinset_cons]
  rw [changeMarks,← hv,firstAt]
  congr 2
  ext t
  simp only [List.toFinset_filter,List.toFinset_map,Finset.image_image,Function.comp_def,
    mem_filter,select,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.forall_mem_map,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,levels X _ _ hy,List.mem_toFinset]
  simp [imp_iff_not_or]

end DSA.Machine.Tiny
