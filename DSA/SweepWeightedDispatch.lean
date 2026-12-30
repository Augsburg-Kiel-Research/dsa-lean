/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SweepWeightedProof

@[expose] public section

/-!
# Traversing the gaps between consecutive weighted marks
-/
namespace DSA.Machine.Tiny.Forest

open DSA.Box DSA.Box.Auxiliary Finset
open DSA.Machine.Boxing.Outer (Answer combine)

variable {ι : Type} (X : Instance ι) (tag : ι ↪ ℕ) {τ : ℚ} {ms : List ℚ}
    {as xs : List ι} {k : ℕ} {f : ι → ℕ} {D : ℚ → Prop}

def core (τ : ℚ) (k : ℕ) (as xs : List ι) (f : ι → ℕ) : Core :=
  ((k,τ),Boxing.call X tag as xs f)

theorem gap_children (hm : ms ≠ []) (i : ι) (ys : List ι) :
    let zs := i::ys
    let p := fun j => decide (key ms (X.start j) = key ms (X.start i))
    children (ms,core X tag τ k as zs f) =
      [([],core X tag τ k as (zs.filter p) f),
       (ms,core X tag τ k as (zs.filter fun j => !p j) f)] := by
  have hn := List.isEmpty_eq_false_iff.mpr hm
  simp only [children,core,Boxing.call,List.map_cons,List.isEmpty_cons,hn,Bool.false_eq_true,
    ↓reduceIte,dispatch]
  simp only [← List.map_cons,List.filter_map,Function.comp_def]
  rfl

theorem gap_empty (hm : ms ≠ []) (xs : List ι) :
    work (ms,core X tag τ k as xs f) = ([],[]) := by simp [work,hm]

variable [DecidableEq ι]

theorem partitioned (p : ι → Bool) (xs : List ι) :
    Disjoint (xs.filter p).toFinset (xs.filter fun i => !p i).toFinset ∧
    (xs.filter p).toFinset ∪ (xs.filter fun i => !p i).toFinset = xs.toFinset := by
  constructor
  · simp [disjoint_left]; exact fun _ _ h _ => h
  · rw [← List.toFinset_append]
    ext i
    simp only [List.mem_toFinset]
    exact (List.filter_append_perm p xs).mem_iff

theorem gap_traversal (hm : ms ≠ []) (hb : ∀ i ∈ as.toFinset, f i < k)
    (hc : ∀ j < k, ∀ t, D t → added X.height (here X as.toFinset t) f j ≤ τ^18)
    (hin : ∀ i ∈ xs,∀ t,X.Active i t → D t)
    (hk : ∀ i ∈ xs, ∀ t, X.Active i t → key ms t = key ms (X.start i))
    (hsolve : ∀ E, Child D ms.toFinset E → ∀ ys : List ι, ys ≠ [] → ys.Sublist xs →
      (∀ i ∈ ys,∀ t,X.Active i t → E t) → ∃ a,
      Solved X τ tag E as.toFinset k f ys a ∧
        Trace ([],core X tag τ k as ys f) (4*ys.length - 2) a) :
    ∃ a, Solved X τ tag D as.toFinset k f xs a ∧
      Trace (ms,core X tag τ k as xs f) (4*xs.length+1) a := by
  suffices ∀ n (ys : List ι), ys.length ≤ n → ys.Sublist xs →
      ∀ U : ℚ → Prop, (∀ t, U t → D t) → (∀ i ∈ ys,∀ t,X.Active i t → U t) →
      ∃ a, Solved X τ tag U as.toFinset k f ys a ∧
        Trace (ms,core X tag τ k as ys f) (4*ys.length+1) a from
    this xs.length xs le_rfl (List.Sublist.refl _) D (fun _ h => h) hin
  have leaf (U : ℚ → Prop) (hU : ∀ t, U t → D t) :
      ∃ a, Solved X τ tag U as.toFinset k f [] a ∧
        Trace (ms,core X tag τ k as [] f) 1 a := by
    refine ⟨([],[]),Solved.empty hb (fun _ hj _ ht => hc _ hj _ (hU _ ht)),?_⟩
    have h := Trace.leaf (q := (ms,core X tag τ k as [] f)) rfl (le_refl 1)
    rw [gap_empty X tag hm] at h
    exact h
  intro n
  induction n with
  | zero =>
    intro ys h _ U hU _
    have he : ys = [] := by simpa using h
    rw [he]
    exact leaf U hU
  | succ n ih =>
    intro ys hlen hsub U hU hy
    cases ys with
    | nil => exact leaf U hU
    | cons j ys =>
      let z := key ms (X.start j)
      let p : ι → Bool := fun i => decide (key ms (X.start i) = z)
      let yes := (j::ys).filter p
      let no := (j::ys).filter (fun i => !p i)
      let E := fun t => U t ∧ key ms t = z
      let F := fun t => U t ∧ key ms t ≠ z
      have hj : j ∈ yes := List.mem_filter.mpr ⟨List.mem_cons_self ..,by simp [p,z]⟩
      have hchild : Child D ms.toFinset E := by
        refine ⟨fun _ h => hU _ h.1,fun s t hs ht m hm hmt => ?_⟩
        exact (same_side (List.mem_toFinset.mp hm) (ht.2.trans hs.2.symm)).mp hmt
      have hyes (i : ι) (hi : i ∈ yes) (t : ℚ) (ha : X.Active i t) : E t := by
        obtain ⟨hi,hp⟩ := List.mem_filter.mp hi
        exact ⟨hy i hi t ha,(hk i (hsub.subset hi) t ha).trans (of_decide_eq_true hp)⟩
      have hno (i : ι) (hi : i ∈ no) (t : ℚ) (ha : X.Active i t) : F t := by
        obtain ⟨hi,hp⟩ := List.mem_filter.mp hi
        refine ⟨hy i hi t ha,fun he => ?_⟩
        have h : p i = true := decide_eq_true ((hk i (hsub.subset hi) t ha).symm.trans he)
        simp [h] at hp
      obtain ⟨u,hu,ht⟩ := hsolve E hchild yes (List.ne_nil_of_mem hj)
        (List.filter_sublist.trans hsub) hyes
      have hp : (yes ++ no).Perm (j::ys) := List.filter_append_perm p _
      have hs := hp.length_eq
      rw [List.length_append] at hs
      have hypos := List.length_pos_of_mem hj
      obtain ⟨v,hv,ht'⟩ := ih no (by omega) (List.filter_sublist.trans hsub) F
        (fun _ h => hU _ h.1) hno
      obtain ⟨hd,he⟩ := partitioned p (j::ys)
      exact ⟨combine u v,hu.join hv List.filter_sublist List.filter_sublist hd he hb
        (by intro t; unfold E F; tauto) (fun _ h h' => h'.2 h.2),
        Trace.two (gap_children X tag hm _ _) (gap_empty X tag hm _) ht ht' (by omega)⟩

end DSA.Machine.Tiny.Forest
