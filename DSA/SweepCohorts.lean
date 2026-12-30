/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedGroup
public import DSA.BoxMachineMedian

@[expose] public section

/-!
# Assigning each marked request to its first mark
-/
namespace DSA.Machine.Tiny

open DSA.Box DSA.Box.Ordinary Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Machine.SweepTape (TinyInput tinyCode)

abbrev CohortInput := List ℚ × TinyInput
abbrev cohortCode := encProd (encList encRat) tinyCode

def firstMark (ms : List ℚ) (i : Boxing.Item) :=
  (ms.find? fun t => Boxing.Median.atTime t i).getD 0

def cohort (p : CohortInput) (m : ℚ) :=
  batch (p.2.1,p.2.2.filter fun i => decide (firstMark p.1 i = m))

def batches (p : CohortInput) (ms : List ℚ) :=
  Boxing.Median.collect (ms.map (cohort p))

theorem firstMark_time : ComputableInPolyTime
    (fun p : List ℚ × Boxing.Item => firstMark p.1 p.2)
    (encProd (encList encRat) Boxing.itemCode) encRat :=
  (findWith (Boxing.Median.atTime_time.comp ((snd _ _).prod (fst _ _))) (snd _ _)
    (fst _ _)).optionGetDWithInput (const 0)

theorem cohort_time : ComputableInPolyTime (fun q : CohortInput × ℚ => cohort q.1 q.2)
    (encProd cohortCode encRat) Boxing.groupCode := by
  have hp := fst cohortCode encRat
  apply batch_time.comp
  apply ComputableInPolyTime.prod hp.snd'.fst'
  apply filterWithInput hp.snd'.snd'
  have hu := fst (encProd cohortCode encRat) Boxing.itemCode
  have he := rat_eq' (firstMark_time.comp (hu.fst'.fst'.prod (snd _ _))) hu.snd'
  exact he.of_enc_eq fun _ => rfl

theorem batches_time : ComputableInPolyTime (fun p : CohortInput => batches p p.1)
    cohortCode Boxing.groupCode :=
  Boxing.Median.collect_time.comp (mapWith cohort_time id' (fst _ _))

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : Instance ι} {τ : ℚ}

omit [Fintype ι] in
theorem labels_append (gs hs : List (List ι)) : labels (gs ++ hs) = labels gs ∪ labels hs := by
  rw [labels,List.toFinset_append,image_union]
  rfl

theorem batches_spec (tag : ι ↪ ℕ) {xs : List ι} {ms : List ℚ}
    (ht : 0 < τ) (h1 : τ ≤ 1) (hp : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (hx : xs.Nodup) (hm : ∀ i ∈ xs, ∃ t ∈ ms, X.Active i t) (hn : ms.Nodup) :
    ∃ (rs : List ι) (gs : List (List ι)),
      batches (ms,τ,xs.map (Boxing.item X tag)) ms =
        (rs.map (Boxing.item X tag),gs.map (List.map (Boxing.item X tag))) ∧
      rs.Nodup ∧ (∀ s ∈ gs, s.Sublist xs) ∧
      Family X τ xs.toFinset rs.toFinset (labels gs) ∧
      ∑ i ∈ rs.toFinset, X.height i ≤ ms.length * (2*(τ^3+τ^40)) := by
  let row := Boxing.item X tag
  let f := fun i => firstMark ms (row i)
  let p := (ms,τ,xs.map row)
  have he (i : ι) (hi : i ∈ xs) : f i ∈ ms ∧ X.Active i (f i) := by
    unfold f firstMark
    cases h : ms.find? (fun t => Boxing.Median.atTime t (row i)) with
    | none =>
      obtain ⟨t,ht,ha⟩ := hm i hi
      have hh := List.find?_eq_none.mp h t ht
      simp [Boxing.Median.atTime,row,Boxing.item,ha.1,ha.2] at hh
    | some t =>
      exact ⟨List.mem_of_find?_eq_some h,by
        simpa [Boxing.Median.atTime,row,Boxing.item,Instance.Active] using List.find?_some h⟩
  let sub := fun ks : List ℚ => xs.toFinset.filter fun i => f i ∈ ks
  have full : sub ms = xs.toFinset :=
    filter_true_of_mem (fun i hi => (he i (List.mem_toFinset.mp hi)).1)
  rw [← full]
  -- Keep the first-mark function and input list fixed during the induction.
  change ∃ (rs : List ι) (gs : List (List ι)), batches p ms =
    (rs.map row,gs.map (List.map row)) ∧ rs.Nodup ∧ (∀ s ∈ gs, s.Sublist xs) ∧
    Family X τ (sub ms) rs.toFinset (labels gs) ∧
    ∑ i ∈ rs.toFinset, X.height i ≤ ms.length * (2*(τ^3+τ^40))
  generalize hs : ms = ks at hn ⊢
  clear hs
  induction ks with
  | nil =>
    refine ⟨[],[],rfl,by simp,by simp,?_,by simp⟩
    constructor <;> simp [sub,labels,here,present,absent]
  | cons k ks ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨r,g,hb,hr,hg,hf,hw⟩ := ih hn
    let ys := xs.filter fun i => decide (f i = k)
    have ha (i : ι) (hi : i ∈ ys) : X.Active i k := by
      obtain ⟨hi,h⟩ := List.mem_filter.mp hi
      exact of_decide_eq_true h ▸ (he i hi).2
    obtain ⟨r',g',hb',hr',hg',hf',hw'⟩ := batch_spec tag ht h1 hp hh (hx.filter _) ha
    have hc : cohort p k = (r'.map row,g'.map (List.map row)) := by
      rw [cohort]
      simp only [p,List.filter_map]
      exact hb'
    have hdis : Disjoint ys.toFinset (sub ks) := by
      refine disjoint_left.mpr fun i hi hs => hnot ?_
      have he := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
      exact he ▸ (mem_filter.mp hs).2
    have hd := hdis.mono hf'.subset hf.subset
    have ha' : sub (k::ks) = ys.toFinset ∪ sub ks := by
      ext i
      simp [sub,ys,and_or_left]
    refine ⟨r' ++ r,g' ++ g,?_,?_,?_,?_,?_⟩
    · have hcons : batches p (k::ks) =
          ((cohort p k).1 ++ (batches p ks).1,(cohort p k).2 ++ (batches p ks).2) := rfl
      rw [hcons,hc,hb,List.map_append,List.map_append]
    · refine List.nodup_append.mpr ⟨hr'.nodup (hx.filter _),hr,?_⟩
      exact fun i hi j hj he => disjoint_left.mp hd
        (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr (he.symm ▸ hj))
    · intro s hs
      exact (List.mem_append.mp hs).elim (fun h => (hg' _ h).trans List.filter_sublist) (hg _)
    · rw [ha',List.toFinset_append,labels_append]
      exact hf'.join hf hdis
    · rw [List.toFinset_append,sum_union hd,List.length_cons,Nat.cast_succ,add_mul,one_mul,
        add_comm (_ * _)]
      exact add_le_add hw' hw

end DSA.Machine.Tiny
