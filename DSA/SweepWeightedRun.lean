/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedNode

@[expose] public section

/-!
# Polynomial-time execution of the tiny-request recursion
-/
namespace DSA.Machine.Tiny.Forest

open DSA.Box DSA.Box.Auxiliary DSA.Box.Algorithm DSA.Box.Ordinary Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Machine.Boxing.Outer (Answer combine resultCode)
open DSA.Machine.SweepTape (TinyInput tinyCode)

def assign (p : TinyInput) : Answer :=
  if p.2.isEmpty then ([],[]) else execute ([],(0,p.1),[],p.2)

theorem assign_time : ComputableInPolyTime assign tinyCode resultCode := by
  have hx := snd encRat (encList Boxing.itemCode)
  exact ((listIsEmpty (encA := Boxing.itemCode)).comp hx).ite (const ([],[]))
    (execute_time.comp ((const []).prod (((const 0).prod (fst _ _)).prod ((const []).prod hx))))

variable {ι : Type} [DecidableEq ι] [Fintype ι] {X : Instance ι} (tag : ι ↪ ℕ)
    {τ : ℚ} {D : ℚ → Prop} {as xs : List ι} {k : ℕ} {f : ι → ℕ}

theorem traversal (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hpeak : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (n : ℕ) (hlen : xs.length ≤ n)
    (hx : xs ≠ []) (hn : xs.Nodup) (ha : as.Nodup) (hdis : Disjoint as.toFinset xs.toFinset)
    (hv : Valid X D as.toFinset τ k f) (hin : ∀ i ∈ xs,∀ t,X.Active i t → D t) :
    ∃ a, Solved X τ tag D as.toFinset k f xs a ∧
      Trace ([],core X tag τ k as xs f) (4*xs.length-2) a := by
  induction n generalizing xs as k f D with
  | zero => exact (hx (by simpa using hlen)).elim
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons j ys =>
      let xs := j::ys
      let A := as.toFinset
      let E := support X xs
      let M := insert (X.start j) (changeMarks X A E τ)
      let ms := M.sort
      let p := hits X ms
      let yes := xs.filter p
      let rest := xs.filter fun i => !p i
      have he (t : ℚ) (ht : E t) : D t := by
        obtain ⟨i,hi,ha⟩ := ht
        exact hin i hi t ha
      have h := restrict_valid hv he
      have hm : ms.toFinset = M := by simp [ms]
      have hvar : (∑ i ∈ changing X A E, X.height i) ≤ 2 :=
        h.varies.trans (by nlinarith)
      have hb : (ms.length : ℚ) ≤ 3/τ := by
        rw [show ms.length = M.card from Finset.length_sort ..]
        exact changeMarks_card ht (by linarith) (X.start j) hvar
      have hp : points (core X tag τ k as xs f) = ms :=
        marked X tag as xs f τ (X.start j) ha
      have hc : changeMarks X A E τ ⊆ ms.toFinset := by rw [hm]; exact subset_insert _ _
      obtain ⟨rs,gs,l,g,hr,hg,hf,happ,hwork,hchild⟩ :=
        node tag ht h1 hpeak hh hx hn ha hdis h hc hp (sort_nodup ..) hb
      have hpm : X.start j ∈ ms := by simp [ms,M]
      have hsml : rest.length < (j::ys).length := shorter (i := j)
        (List.mem_cons_self ..) (hits_iff.mpr ⟨X.start j,hpm,X.active_start j⟩)
      have hkey (i : ι) (hi : i ∈ rest) (t : ℚ) (ha : X.Active i t) :
          key ms t = key ms (X.start i) := by
        apply avoid_key _ ha
        intro m hmem hac
        have hey : p i = true := hits_iff.mpr ⟨m,hmem,hac⟩
        have hno := (List.mem_filter.mp hi).2
        simp [hey] at hno
      let bs := as ++ rs
      have hset : bs.toFinset = A ∪ rs.toFinset := List.toFinset_append
      have hn' : bs.Nodup := by
        refine List.nodup_append.mpr ⟨ha,hr,?_⟩
        intro i hi u hu heu
        have hmem : u ∈ yes := List.mem_toFinset.mp (hf.subset (List.mem_toFinset.mpr hu))
        exact disjoint_left.mp hdis (List.mem_toFinset.mpr hi)
          (List.mem_toFinset.mpr (heu.symm ▸ (List.mem_filter.mp hmem).1))
      obtain ⟨hsep,hpart⟩ := partitioned p xs
      have hdis' : Disjoint bs.toFinset rest.toFinset := by
        rw [hset]
        apply disjoint_union_left.mpr
        exact ⟨hdis.mono_right (by
          intro i hi
          exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1),
          hsep.mono_left hf.subset⟩
      have hrin (i : ι) (hi : i ∈ rest) (t : ℚ) (ha : X.Active i t) : E t :=
        ⟨i,(List.mem_filter.mp hi).1,ha⟩
      have hrec : ∃ a, Solved X τ tag E bs.toFinset l g rest a ∧
          Trace (ms,core X tag τ l bs rest g) (4*rest.length+1) a := by
        apply gap_traversal X tag (List.ne_nil_of_mem hpm) (by rw [hset]; exact happ.bound)
          (by rw [hset]; exact happ.capacity) hrin hkey
        intro U hU zs hz hsub hin'
        have hlen' := hsub.length_le
        apply ih (by omega) hz (hsub.nodup (hn.filter _)) hn' _ _ hin'
        · exact hdis'.mono_right (fun _ hi =>
            List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hi)))
        · rw [hset]
          exact happ.child U hU
      obtain ⟨a,hs,ht'⟩ := hrec
      rw [hset] at hs
      refine ⟨_,?_,Trace.one hchild ht' (by omega)⟩
      rw [hwork]
      exact (hs.prepend hr hg hf List.filter_sublist List.filter_sublist hsep hpart ht
        (fun i hi _ ha => ⟨i,hi,ha⟩) happ).widen hv he

theorem assign_spec (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hpeak : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (hn : xs.Nodup) (hx : ∀ i, i ∈ xs) :
    ∃ (rs : List ι) (gs : List (List ι)) (r : ι → ℕ) (n : ℚ → ℕ),
      assign (τ,xs.map (Boxing.item X tag)) = answer X tag rs gs r ∧
      rs.Nodup ∧ (∀ s ∈ gs,s.Sublist xs) ∧ Family X τ univ rs.toFinset (labels gs) ∧
      Root X τ rs.toFinset r n := by
  have he : xs.toFinset = univ := by ext i; simp [hx i]
  have hv : Valid X (fun _ => True) ([] : List ι).toFinset τ 0 (fun _ => 0) :=
    by simpa using root_valid X (fun _ => True) ht
  have hs : Solved X τ tag (fun _ => True) ([] : List ι).toFinset 0 (fun _ => 0) xs
      (assign (τ,xs.map (Boxing.item X tag))) := by
    by_cases h : xs = []
    · subst xs
      exact Solved.empty hv.bound hv.capacity
    obtain ⟨a,hsol,ht'⟩ := traversal tag ht h1 hpeak hh xs.length le_rfl h hn
      (by simp) (by simp) hv (by simp)
    have hrun := ht'.execute_eq (by simp [count,core,Boxing.call]; omega)
    simp only [assign,List.isEmpty_map,List.isEmpty_eq_false_iff.mpr h,Bool.false_eq_true,↓reduceIte]
    rw [← hrun] at hsol
    exact hsol
  obtain ⟨rs,gs,r,n,hout,hr,hg,hf,hs⟩ := hs
  rw [he] at hf
  exact ⟨rs,gs,r,n,hout,hr,hg,hf,by simpa using hs⟩

end DSA.Machine.Tiny.Forest
