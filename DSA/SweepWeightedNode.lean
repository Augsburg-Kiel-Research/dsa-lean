/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedDispatch

@[expose] public section

/-!
# Weighted node computation

First-mark groups emit their remaining requests in cohort order.
Filtering the original hit list recovers those same requests in
the order used for the row scan.
-/
namespace DSA.Machine.Tiny.Forest

open DSA.Box DSA.Box.Auxiliary DSA.Box.Algorithm DSA.Box.Ordinary Finset

variable {ι : Type} [DecidableEq ι] {X : Instance ι} (tag : ι ↪ ℕ)
    {τ : ℚ} {ms : List ℚ} {as xs rs : List ι} {k : ℕ} {f : ι → ℕ}

theorem filtered (h : rs.toFinset ⊆ xs.toFinset) :
    ∃ ys : List ι, ys.Sublist xs ∧ ys.toFinset = rs.toFinset ∧
      ((xs.map (Boxing.item X tag)).filter fun i => decide (i ∈ rs.map (Boxing.item X tag))) =
        ys.map (Boxing.item X tag) := by
  let row := Boxing.item X tag
  have hj : Function.Injective row := fun _ _ he => tag.injective (congrArg Prod.snd he)
  refine ⟨xs.filter (fun i => decide (row i ∈ rs.map row)),List.filter_sublist,?_,?_⟩
  · ext i
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro ⟨_,j,hj',he⟩
      exact hj he ▸ hj'
    · intro hi
      exact ⟨List.mem_toFinset.mp (h (List.mem_toFinset.mpr hi)),i,hi,rfl⟩
  · rw [List.filter_map]
    rfl

theorem node_table [Fintype ι] (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hpeak : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (ha : as.Nodup) (hr : rs.Nodup) (hdis : Disjoint as.toFinset rs.toFinset)
    (hd : ∃ t, support X xs t) (h : Valid X (support X xs) as.toFinset τ k f)
    (hm : changeMarks X as.toFinset (support X xs) τ ⊆ ms.toFinset)
    (hs : ∑ i ∈ rs.toFinset, X.height i ≤ 7*τ^2)
    (hit : ∀ i ∈ rs.toFinset, ∃ t ∈ ms.toFinset, X.Active i t)
    (he : residue (core X tag τ k as xs f) = rs.map (Boxing.item X tag)) :
    ∃ l g, Applied X (support X xs) as.toFinset rs.toFinset τ k f ms.toFinset l g ∧
      table (core X tag τ k as xs f) = (l,entries X tag rs g) := by
  let p := (τ^18,Boxing.touched (Boxing.call X tag as xs f))
  have hp : previous p = reserve X (support X xs) as.toFinset τ k f := previous_eq ha h.bound
  have hold (j : ℕ) (hj : j < k) : previous p j ≤ p.1 := by
    rw [hp,reserve,ite_eq_left hj]
    exact min_le_left _ _
  have hz (j : ℕ) (hj : k ≤ j) : previous p j = 0 := by
    rw [hp,reserve,ite_eq_right (not_lt.mpr hj)]
  have heps : τ^40 ≤ p.1 := pow_le_pow_of_le_one ht.le (by linarith) (by decide)
  obtain ⟨l,r,hrow,hins⟩ := inserted X tag p hold hz heps hh hr
  rw [hp] at hins
  obtain ⟨g,hg,hgr⟩ := inserted_step h ht h1 hd hpeak hdis hs hm hit hins
  refine ⟨l,g,hg,?_⟩
  have hag : entries X tag rs g = entries X tag rs r :=
    entries_eq fun i hi => hgr i (List.mem_toFinset.mpr hi)
  rw [hag,table,job,he]
  exact hrow

theorem node [Fintype ι] (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hpeak : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (hx : xs ≠ []) (hn : xs.Nodup) (ha : as.Nodup) (hdis : Disjoint as.toFinset xs.toFinset)
    (h : Valid X (support X xs) as.toFinset τ k f)
    (hm : changeMarks X as.toFinset (support X xs) τ ⊆ ms.toFinset)
    (he : points (core X tag τ k as xs f) = ms) (hms : ms.Nodup)
    (hb : (ms.length : ℚ) ≤ 3/τ) :
    let ys := xs.filter (hits X ms)
    let zs := xs.filter (fun i => !hits X ms i)
    let p := core X tag τ k as xs f
    ∃ (rs : List ι) (gs : List (List ι)) (l : ℕ) (g : ι → ℕ),
      rs.Nodup ∧ (∀ s ∈ gs,s.Sublist ys) ∧ Family X τ ys.toFinset rs.toFinset (labels gs) ∧
      Applied X (support X xs) as.toFinset rs.toFinset τ k f ms.toFinset l g ∧
      work ([],p) = answer X tag rs gs g ∧
      children ([],p) = [(ms,core X tag τ l (as ++ rs) zs g)] := by
  intro ys zs p
  let row := Boxing.item X tag
  have hd : ∃ t, support X xs t := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs hx
    exact ⟨X.start i,i,hi,X.active_start i⟩
  have hy : ∀ i ∈ ys, ∃ t ∈ ms,X.Active i t :=
    fun i hi => hits_iff.mp (List.mem_filter.mp hi).2
  obtain ⟨rs₀,gs,hbatch,_,hg,hf,hw⟩ := batches_spec tag ht (by linarith) hpeak hh
    (hn.filter _) hy hms
  obtain ⟨rs,hr,hrs,hfilter⟩ := filtered tag (X := X) hf.subset
  rw [← hrs] at hf hw
  have hhit : hit p = ys.map row := by
    rw [hit,show points p = ms from he]
    exact congrArg Prod.fst (Boxing.split_eq X tag xs ms)
  have hunhit : unhit p = zs.map row := by
    rw [unhit,show points p = ms from he]
    exact congrArg Prod.snd (Boxing.split_eq X tag xs ms)
  have hgroup : groups p = (rs₀.map row,gs.map (List.map row)) := by
    rw [groups,hhit,show points p = ms from he]
    exact hbatch
  have hres : residue p = rs.map row := by
    rw [residue,hhit,hgroup]
    exact hfilter
  have hs : ∑ i ∈ rs.toFinset, X.height i ≤ 7*τ^2 :=
    hw.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans (residual_bound ht h1))
  have hr' := hr.nodup (hn.filter _)
  have hdis' : Disjoint as.toFinset rs.toFinset := by
    apply hdis.mono_right
    intro i hi
    exact List.mem_toFinset.mpr (List.filter_sublist.subset (hr.subset (List.mem_toFinset.mp hi)))
  obtain ⟨l,g,happ,htable⟩ := node_table tag ht h1 hpeak hh ha hr' hdis' hd h hm hs
    (fun i hi => by
      obtain ⟨t,ht,ha⟩ := hy i (hr.subset (List.mem_toFinset.mp hi))
      exact ⟨t,List.mem_toFinset.mpr ht,ha⟩) hres
  refine ⟨rs,gs,l,g,hr',hg,hf,happ,?_,?_⟩
  · change ((table p).2,(groups p).2) = _
    rw [hgroup,show table p = _ from htable]
    rfl
  · have hn : p.2.2.isEmpty = false := by simp [p,core,Boxing.call,hx]
    have hentries : p.2.1 ++ entries X tag rs g = entries X tag (as ++ rs) g := by
      have hold : entries X tag as g = entries X tag as f :=
        entries_eq fun i hi => happ.old i (List.mem_toFinset.mpr hi)
      change entries X tag as f ++ _ = _
      rw [← hold,entries,entries,entries,List.map_append]
    simp only [children,hn,Bool.false_eq_true,↓reduceIte,List.isEmpty_nil,branch,
      show table p = _ from htable,show points p = ms from he,hunhit,hentries]
    rfl

end DSA.Machine.Tiny.Forest
