/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WirePeakThree
public import DSA.Hardness.WireGap
public import DSA.Hardness.WireFillPromise

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime

@[expose] public section

namespace DSA.Hardness.Wire
open Triples ClauseInput Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM


namespace PeakProblem
open Fixed ThreePadding ComputableInPolyTime

/-! One extra slot after all departures makes the occurrence of height
one unconditional. The original jobs still form an initial segment.
The horizon is computed from the unary list before binary output. -/

def spanEnd (s : List Job) : ℕ := (s.map (fun j => j.2.1)).sum

private theorem stop_le (s : List Job) (i : Fin s.length) : (s.get i).2.1 ≤ spanEnd s := by
  have aux (l : List Job) (j : Job) (hj : j ∈ l) : j.2.1 ≤ spanEnd l := by
    unfold spanEnd
    induction l with
    | nil => simp at hj
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp hj with rfl | m
      · exact Nat.le_add_right _ _
      · exact (ih m).trans (Nat.le_add_left _ _)
  exact aux _ _ (List.get_mem s i)

private def stretch (s : List Job) (h : Proper s) : Prefix (Fin s.length) where
  T := spanEnd s
  start i := (s.get i).1
  stop i := (s.get i).2.1
  height i := (s.get i).2.2
  red _ := false
  valid i := (h i).1
  pos i := (h i).2
  endBy i := (stop_le s i).trans (Nat.le_succ _)

private theorem plain {s : List Job} (h : Proper s) : Prints (job (stretch s h)) s := by
  refine ⟨List.finRange _,List.nodup_finRange _,fun _ => List.mem_finRange _,?_⟩
  change (List.finRange s.length).map s.get = s
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

def addUnits (x : Query) : Query := (x.1,x.2.1,fill x.2.1 (spanEnd x.2.2 + 1) x.2.2)

private theorem full_palette {s : List Job} {K : ℕ} (h : Proper s) (hk : 0 < K) :
    palette (fill K (spanEnd s + 1) s) = insert 1 (palette s) := by
  apply Finset.Subset.antisymm
  · rw [(plain h).palette]
    exact (plain h).fill_palette K
  · apply Finset.insert_subset_iff.mpr
    constructor
    · have zero : mass s (spanEnd s) = 0 := by
        rw [(plain h).mass]
        have empty : (stretch s h).input.live (spanEnd s) = ∅ := by
          ext i
          simp only [Instance.live,Finset.mem_filter,Finset.notMem_empty,iff_false]
          rintro ⟨_,_,lt⟩
          exact (not_lt_of_ge (Nat.cast_le.mpr (stop_le s i))) lt
        rw [empty,Finset.sum_empty]
      simp only [palette,List.mem_toFinset,fill,List.mem_map]
      refine ⟨(spanEnd s,spanEnd s+1,1),List.mem_append_right _ ?_,rfl⟩
      exact List.mem_map.mpr ⟨(spanEnd s,0),by simp [zero,hk],rfl⟩
    · intro a ha
      simp only [palette,fill,List.map_append,List.mem_toFinset,List.mem_append] at *
      exact Or.inl ha

theorem poly_fourQuery (n : ℕ) :
    ComputableInPolyTime (fun φ => addUnits (threeQuery n 1 φ)) encCNF encQuery := by
  have hm := poly_repeatedCount n
  have hk := ThreePadding.poly_peak.comp hm
  have hs := poly_threeSchedule n
  have ht : ComputableInPolyTime (fun φ => spanEnd (threeSchedule n φ)) encCNF encUnary := by
    unfold spanEnd
    apply unary_sum.comp
    apply mapWithInput hs
    polytime
  exact poly_combine ((unary_mul' (const 1) poly_side).comp hm) hk
    (poly_fill hk (unary_succ.comp ht) hs)

structure ConstantFour (s : List Job) (K : ℕ) : Prop where
  proper : Proper s
  low : 2 ≤ K
  peak : (read s proper).peak = K
  heights : palette s = {1,5,6,32}
  uniform : ∃ N : ℕ, 0 < N ∧ (∀ i, (s.get i).2.1 ≤ N) ∧
    ∀ t : ℚ, 0 ≤ t → t < N → (read s proper).load t = K

variable {x : Query} {c : ℝ} {Y : Prop}

theorem Cases.four (g : Cases threeHeights (sqrtCut c) Y x) :
    ConstantFour (addUnits x).2.2 x.2.1 ∧
    ∀ h : Proper (addUnits x).2.2, ∀ H,
      (read (addUnits x).2.2 h).Feasible H ↔ (read x.2.2 g.proper).Feasible H := by
  let P := stretch x.2.2 g.proper
  have p := plain g.proper
  have pk : P.input.peak = x.2.1 := g.peak
  have u := p.fill x.2.1
  obtain ⟨e,he⟩ := u.index
  refine ⟨⟨u.proper,g.low,p.fill_peak pk u.proper,?_,⟨P.T+1,Nat.succ_pos _,?_,
    fun _ lo hi => p.fill_load pk u.proper lo hi⟩⟩,fun h H => p.fill_feasible pk h H⟩
  · have eq : palette x.2.2 = {5,6,32} := g.domain
    exact (full_palette g.proper (lt_of_lt_of_le (by decide : 0 < 2) g.low)).trans
      (congrArg (insert 1) eq)
  · intro i
    exact (congrArg (fun z : Job => z.2.1) (he i)).le.trans ((P.fill x.2.1).endBy _)

def fourSeparates (c : ℝ) (A : Set Query) : Prop :=
  ∀ x : Query, ∀ hx : ConstantFour x.2.2 x.2.1,
    ((read x.2.2 hx.proper).Feasible x.2.1 → x ∈ A) ∧
    ((∀ H, (read x.2.2 hx.proper).Feasible H → sqrtCut c x.2.1 ≤ H) → x ∉ A)

theorem Cases.four_correct {φ : CNF ℕ} {A : Set Query}
    (g : Cases threeHeights (sqrtCut c) φ.Satisfiable x) (h : fourSeparates c A) :
    φ ∈ SAT ↔ addUnits x ∈ A := by
  obtain ⟨hx,feas⟩ := g.four
  obtain ⟨y,n⟩ := h _ hx
  refine ⟨fun a => y ((feas _ _).mpr (g.yes a)),fun a => ?_⟩
  by_contra neg
  exact n (fun H hf => g.no neg H ((feas _ _).mp hf)) a

def FourListHard (c : ℝ) :=
  ∀ A : Set (List Job), (∀ s K, ∀ hx : ConstantFour s K,
    ((read s hx.proper).Feasible K → s ∈ A) ∧
    ((∀ H, (read s hx.proper).Feasible H → sqrtCut c K ≤ H) → s ∉ A)) →
    NPHard encStorage A

def Four (q : ℕ) :=
  ∃ c : ℝ, 0 < c ∧ Reduction threeHeights (sqrtCut c) q ∧
    FourListHard c ∧ SharpRate (PeakBudget (fourSeparates c)) 1 q

private theorem four_of_reduction {q : ℕ} (r : CNF ℕ → Query)
    (time : ComputableInPolyTime (addUnits ∘ r) encCNF encQuery)
    (g : ∀ φ : CNF ℕ, Cases threeHeights (sqrtCut c) φ.Satisfiable (r φ))
    (size : ∃ B : ℕ, 0 < B ∧ ∀ φ, (r φ).2.1 ≤ B*inputSize φ*(Nat.clog 2 (inputSize φ))^q) :
    FourListHard c ∧ ImageBound (fourSeparates c) (fun x => x.2.1) 1 q := by
  have ok {A : Set Query} (sep : fourSeparates c A) (φ : CNF ℕ) :
      φ ∈ SAT ↔ (addUnits ∘ r) φ ∈ A := (g φ).four_correct sep
  constructor
  · intro A sep
    have test : fourSeparates c {x | x.2.2 ∈ A} := fun x => sep x.2.2 x.2.1
    have hard : NPHard encQuery {x | x.2.2 ∈ A} :=
      CookLevin.SAT_npHard.trans ⟨_,time,ok test⟩
    have proj : ComputableInPolyTime (fun x : Query => x.2.2) encQuery encStorage :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    exact hard.trans ⟨_,proj,fun _ => Iff.rfl⟩
  · obtain ⟨E,hE,he⟩ := size
    exact ⟨_,time,fun _ sep => ⟨ok sep,E,hE,fun φ => by rw [pow_one]; exact he φ⟩⟩

private theorem both_images {q : ℕ} (source : NearSource q) :
    ∃ c : ℝ, 0 < c ∧ Reduction threeHeights (sqrtCut c) q ∧
      FourListHard c ∧ ImageBound (fourSeparates c) (fun x => x.2.1) 1 q := by
  obtain ⟨f,L,p,b,h,near⟩ := source
  obtain ⟨c,hc,g⟩ := three_image h
  let n := threeCopies b
  let r := threeQuery n 1 ∘ f
  have time : ComputableInPolyTime (addUnits ∘ r) encCNF encQuery := (poly_fourQuery n).comp h.time
  refine ⟨c,hc,from_count near ((poly_threeQuery n 1).comp h.time) g,
    four_of_reduction r time (fun φ => (g φ).1) ?_⟩
  obtain ⟨E,he⟩ := near.count
  refine ⟨1024*n*E+1,Nat.succ_pos _,fun φ => ?_⟩
  calc
    _ ≤ _ := (g φ).2.trans (Nat.mul_le_mul_left _ (he φ))
    _ = 1024*n*E*inputSize φ*(Nat.clog 2 (inputSize φ))^q := by unfold n; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem four_image {q : ℕ} (source : NearSource q) :
    ∃ c : ℝ, 0 < c ∧ Reduction threeHeights (sqrtCut c) q ∧
      ImageBound (fourSeparates c) (fun x => x.2.1) 1 q := by
  obtain ⟨c,hc,r,_,image⟩ := both_images source
  exact ⟨c,hc,r,image⟩

theorem four {q : ℕ} (source : NearSource q) : Four q := by
  obtain ⟨c,hc,r,list,image⟩ := both_images source
  exact ⟨c,hc,r,list,image.sharpRate (by decide)⟩

end PeakProblem
end DSA.Hardness.Wire
