/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupOrdered

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

variable [DecidableEq ι] {xs : List ι}

theorem cumulative_spec (X : Instance ι) (tag : ι ↪ ℕ) (key : ι → ℚ) (hn : xs.Nodup) :
    Ranked X xs.toFinset key (cumulative X tag key xs) := by
  have hr := rank_spec X tag xs.toFinset key
  have eq (i : ι) (hi : i ∈ xs.toFinset) :=
    cumulative_eq X tag key hn (List.mem_toFinset.mp hi)
  constructor
  · intro i hi
    rw [eq i hi]; exact hr.low _ hi
  · intro i hi
    rw [eq i hi]; exact hr.high _ hi
  · intro i hi j hj
    rw [eq i hi,eq j hj]; exact hr.sep _ hi _ hj
  · intro i hi j hj
    rw [eq i hi,eq j hj]; exact hr.order _ hi _ hj

def splitCohort (X : Instance ι) (tag : ι ↪ ℕ) (τ : ℚ) (xs : List ι) :
    List ι × List (List ι) :=
  let l := cumulative X tag X.start xs
  let r := cumulative X tag (fun i => -X.stop i) xs
  let p := fun i => decide (l i < τ^3 ∨ r i < τ^3)
  let code := fun i => (⌊l i / τ^6⌋₊,⌊r i / τ^6⌋₊)
  let ys := xs.filter (fun i => !p i)
  let ks := (ys.map code).dedup
  (xs.filter p,ks.map fun g => ys.filter fun i => decide (code i = g))

theorem cohort_spec [Fintype ι] (tag : ι ↪ ℕ) (ht : 0 < τ) (h1 : τ ≤ 1/1000)
    (hp : X.peak ≤ 1) (hh : ∀ i, X.height i ≤ τ^40)
    (hx : xs.Nodup) (hm : ∀ i ∈ xs, X.Active i m) :
    let (rs,gs) := splitCohort X tag τ xs
    rs.Sublist xs ∧ (∀ s ∈ gs, s.Sublist xs) ∧
      Family X τ xs.toFinset rs.toFinset (labels gs) ∧
      ∑ i ∈ rs.toFinset, X.height i ≤ 7*τ^2 := by
  let r : Ranks X xs.toFinset := ⟨_,_,cumulative_spec X tag X.start hx,
    cumulative_spec X tag (fun i => -X.stop i) hx⟩
  let p := fun i => decide (r.left i < τ^3 ∨ r.right i < τ^3)
  let rs := xs.filter p
  let ys := xs.filter fun i => !p i
  let ks := (ys.map (r.index (τ^6))).dedup
  let gs := ks.map fun g => ys.filter fun i => decide (r.index (τ^6) i = g)
  have he : splitCohort X tag τ xs = (rs,gs) := rfl
  rw [he]
  have hr : rs.toFinset = r.residual (τ^3) := by ext; simp [rs,p,Ranks.residual]
  have hy : ys.toFinset = r.ordinary (τ^3) := by ext; simp [ys,p,Ranks.ordinary]
  have hb : labels gs = fibers r τ := by
    unfold labels gs ks
    rw [List.toFinset_map,List.toFinset_dedup,List.toFinset_map,Finset.image_image]
    simp only [Function.comp_def,List.toFinset_filter,decide_eq_true_eq]
    rw [hy]
    rfl
  have hc : ∀ i ∈ xs.toFinset, X.Active i m := fun i hi => hm i (List.mem_toFinset.mp hi)
  have hv : ∑ i ∈ xs.toFinset, X.height i ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (show xs.toFinset ⊆ X.live m from fun i hi =>
      X.mem_live.mpr (hc i hi)) (fun j _ _ => (X.pos j).le)).trans ((X.load_le_peak m).trans hp)
  refine ⟨List.filter_sublist,?_,?_,?_⟩
  · intro s hs
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hs
    exact List.filter_sublist.trans List.filter_sublist
  · rw [hr,hb]
    exact fibers_spec ht (by linarith) r hc hv (fun i _ => hh i)
  · rw [hr]
    apply (r.residual_le (by positivity : 0 ≤ τ^3) (by positivity : 0 ≤ τ^40)
      (fun i _ => hh i)).trans
    have := pow_le_pow_of_le_one ht.le (show τ ≤ 1 by linarith) (show 2 ≤ 40 by decide)
    have := pow_le_pow_of_le_one ht.le (show τ ≤ 1 by linarith) (show 2 ≤ 3 by decide)
    linarith [sq_nonneg τ]

end DSA.RAM.Grouping
