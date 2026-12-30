/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeLayers

@[expose] public section

/-!
# Where each request leaves the recursion

The last node of a request is unique. Its marks decide whether the request
receives a real rank or is replaced by one virtual request per covered child.
-/
namespace DSA.Time
open Finset
variable {ι : Type} {X : Instance ι} {α a : ℚ} {R U V W : Node ι}
    {d e p : ℕ} {i : ι} {t : ℚ}

theorem ancestor (hv : V ∈ level X α a R e) (h : d ≤ e) :
    ∃ U ∈ level X α a R d, V.times ⊆ U.times ∧ V.jobs ⊆ U.jobs := by
  induction e, h using Nat.le_induction generalizing V with
  | base => exact ⟨V,hv,Subset.rfl,Subset.rfl⟩
  | succ e h ih =>
    obtain ⟨W,hw,hv⟩ := level_next.mp hv
    obtain ⟨U,hu,h₁,h₂⟩ := ih hw
    exact ⟨U,hu,(child_step hv).times.trans h₁,(child_step hv).labels.trans h₂⟩

theorem descendant (hu : U ∈ level X α a R d) (hv : V ∈ level X α a R e)
    (h : d < e) (ht : t ∈ U.times) (ht' : t ∈ V.times) :
    ∃ W ∈ children X α a U, V.times ⊆ W.times ∧ V.jobs ⊆ W.jobs := by
  obtain ⟨W,hw,h₁,h₂⟩ := ancestor hv (show d+1 ≤ e from h)
  obtain ⟨P,hp,hw⟩ := level_next.mp hw
  obtain rfl := level_unique hu hp ht ((child_step hw).times (h₁ ht'))
  exact ⟨W,hw,h₁,h₂⟩

theorem level_covers (hu : U ∈ level X α a R d) (hi : i ∈ U.jobs)
    (ht : t ∈ R.times) (hit : X.Active i t) : t ∈ U.times := by
  induction d generalizing U with
  | zero => rwa [level_start.mp hu]
  | succ d ih =>
    obtain ⟨P,hp,hu⟩ := level_next.mp hu
    obtain ⟨hj,_,inside⟩ := (child_jobs hu).mp hi
    exact inside _ (ih hp hj) hit

theorem level_convex (ha : 0 < a) (hu : U ∈ level X α a R d)
    {r s : ℚ} (hr : r ∈ U.times) (hs : s ∈ U.times) (ht : t ∈ R.times)
    (hl : r ≤ t) (hg : t ≤ s) : t ∈ U.times := by
  induction d generalizing U with
  | zero => rwa [level_start.mp hu]
  | succ d ih =>
    obtain ⟨P,hp,hu⟩ := level_next.mp hu
    have ht' := ih hp ((child_step hu).times hr) ((child_step hu).times hs)
    obtain ⟨m,k,rfl⟩ := (mem_children.mp hu).2
    exact slots_convex ha hr hs ht' hl hg

/-- This predicate treats real and long requests uniformly. -/
structure Owner (X : Instance ι) (α a : ℚ) (R : Node ι) (i : ι)
    (d : ℕ) (U : Node ι) : Prop where
  node : U ∈ level X α a R d
  job : i ∈ U.jobs
  last : ∀ W ∈ children X α a U, i ∉ W.jobs

theorem owner_exists (hp : 0 < p) (cap : ∀ t, load X R.jobs t ≤ 1)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (a : ℚ) (hi : i ∈ R.jobs) :
    ∃ d < p, ∃ U, Owner X (1/p) a R i d U := by
  classical
  let D := (range p).filter fun d => ∃ U ∈ level X (1/p) a R d, i ∈ U.jobs
  have memD (j : ℕ) : j ∈ D ↔ j < p ∧ ∃ U ∈ level X (1/p) a R j, i ∈ U.jobs := by
    simp [D]
  have hn : D.Nonempty := ⟨0,(memD 0).mpr ⟨hp,R,level_start.mpr rfl,hi⟩⟩
  let d := D.max' hn
  obtain ⟨hd,U,hu,hj⟩ := (memD d).mp (D.max'_mem hn)
  have he : d < p := hd
  refine ⟨d,he,U,hu,hj,?_⟩
  intro W hw hiw
  have hw' := level_next.mpr ⟨U,hu,hw⟩
  rcases Nat.eq_or_lt_of_le (show d+1 ≤ p from he) with e | lt
  · rw [e] at hw'
    rw [exhausted hp cap root hw'] at hiw
    exact notMem_empty _ hiw
  · have hs : d+1 ∈ D := (memD _).mpr ⟨lt,W,hw',hiw⟩
    exact (Nat.lt_succ_self d).not_ge (le_max' D _ hs)

theorem Owner.not_later (h : Owner X α a R i d U)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times)
    (hv : V ∈ level X α a R e) (hi : i ∈ V.jobs) : e ≤ d := by
  by_contra! hlt
  obtain ⟨W,hw,_,hsub⟩ := descendant h.node hv hlt (level_inside root h.node h.job)
    (level_inside root hv hi)
  exact h.last W hw (hsub hi)

theorem Owner.unique (h : Owner X α a R i d U) (g : Owner X α a R i e V)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) : d = e ∧ U = V := by
  obtain rfl := le_antisymm (g.not_later root h.node h.job) (h.not_later root g.node g.job)
  exact ⟨rfl,level_unique h.node g.node (level_inside root h.node h.job)
    (level_inside root g.node g.job)⟩

theorem Owner.outside (h : Owner X α a R i d U) (hw : W ∈ children X α a U)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) :
    ∃ t ∈ U.times, X.Active i t ∧ t ∉ W.times := by
  by_contra! all
  exact h.last W hw ((child_jobs hw).mpr ⟨h.job,
    all _ (level_inside root h.node h.job) (X.active_start i),all⟩)

theorem Owner.endpoint (h : Owner X α a R i d U)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (ha : 0 < a)
    (hv : V ∈ level X α a R e) (he : d < e) (hn : V.times.Nonempty)
    (touch : ∃ t ∈ V.times, X.Active i t) :
    X.Active i (V.times.min' hn) ∨ X.Active i (V.times.max' hn) := by
  obtain ⟨t,ht,hit⟩ := touch
  obtain ⟨P,hp,hsub,_⟩ := ancestor hv (Nat.zero_le e)
  rw [level_start.mp hp] at hsub
  obtain ⟨W,hw,hv',_⟩ := descendant h.node hv he (level_covers h.node h.job (hsub ht) hit) ht
  obtain ⟨r,hr,hir,hout⟩ := h.outside hw root
  obtain ⟨Q,hq,hu,_⟩ := ancestor h.node (Nat.zero_le d)
  rw [level_start.mp hq] at hu
  apply Time.endpoint X hn ⟨t,ht,hit⟩
  refine ⟨r,hir,?_⟩
  by_contra! h'
  exact hout (hv' (level_convex ha hv (min'_mem _ _) (max'_mem _ _) (hu hr) h'.1.le h'.2.le))

end DSA.Time
