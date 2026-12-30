/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.TimeOwner

@[expose] public section

/-!
# Real and virtual requests

A real request keeps all its slots. A virtual copy specifies the child
which it covers. Distinct copies are different requests, even when they
inherit the same envelope. Their projection to original labels is injective
at each slot.
-/
namespace DSA.Time
open Finset
variable {ι : Type} {X : Instance ι} {α a : ℚ} {R U V W : Node ι}
    {d e p : ℕ} {i : ι} {t : ℚ}

theorem long_owner (hu : U ∈ level X α a R d) (hi : i ∈ U.jobs)
    (hl : Long X (marks X α U) i) : Owner X α a R i d U := by
  refine ⟨hu,hi,?_⟩
  intro W hw hiw
  obtain ⟨s,k,rfl⟩ := (mem_children.mp hw).2
  obtain ⟨m,hm⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hl)
  obtain ⟨hm,hact⟩ := mem_filter.mp hm
  exact slots_nomark (((child_jobs hw).mp hiw).2.2 _ ((marked X α U).subset hm) hact) hm

structure Ranked (ι : Type) where
  label : ι
  depth : ℕ
  node : Node ι
  copy : Option (Node ι)

namespace Ranked

def Valid (X : Instance ι) (α a : ℚ) (R : Node ι) (p : ℕ) (q : Ranked ι) :=
  q.depth < p ∧ Owner X α a R q.label q.depth q.node ∧
  match q.copy with
  | none => ¬ Long X (marks X α q.node) q.label
  | some V => q.depth+1 < p ∧ Long X (marks X α q.node) q.label ∧
    V ∈ children X α a q.node ∧ ∀ t ∈ V.times, X.Active q.label t

def Active (X : Instance ι) (q : Ranked ι) (t : ℚ) :=
  match q.copy with
  | none => t ∈ q.node.times ∧ X.Active q.label t
  | some V => t ∈ V.times

variable {q r : Ranked ι}

theorem Valid.original (h : Valid X α a R p q) (ht : Active X q t) :
    t ∈ q.node.times ∧ X.Active q.label t := by
  obtain ⟨i,d,U,_|V⟩ := q
  · exact ht
  · obtain ⟨_,_,_,_,hw,hcov⟩ := h
    exact ⟨(child_step hw).times ht,hcov _ ht⟩

theorem Valid.unique (h : Valid X α a R p q) (g : Valid X α a R p r)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (ht : Active X q t) (ht' : Active X r t)
    (he : q.label = r.label) : q = r := by
  obtain ⟨i,d,U,u⟩ := q
  obtain ⟨j,e,V,v⟩ := r
  change i = j at he
  subst j
  obtain ⟨rfl,rfl⟩ := (show Owner X α a R i d U from h.2.1).unique
    (show Owner X α a R i e V from g.2.1) root
  cases u <;> cases v
  · rfl
  · exact (h.2.2 g.2.2.2.1).elim
  · exact (g.2.2 h.2.2.2.1).elim
  · obtain rfl := child_unique h.2.2.2.2.1 g.2.2.2.2.1 ht ht'
    rfl

theorem Valid.disjoint (h : Valid X α a R p q) (g : Valid X α a R p r)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (ht : Active X q t) (ht' : Active X r t)
    (hne : q ≠ r) {y : ι → ℝ} {H : ℝ} (pack : X.Fits y H) :
    y q.label + X.height q.label ≤ y r.label ∨ y r.label + X.height r.label ≤ y q.label :=
  pack.sep q.label r.label (fun he => hne (h.unique g root ht ht' he))
    (X.meet_of_active (h.original ht).2 (g.original ht').2)

theorem Valid.agrees (h : Valid X α a R p q) (hv : V ∈ level X α a R e)
    (he : q.depth < e) (ht : t ∈ V.times) (hit : Active X q t) {s : ℚ} (hs : s ∈ V.times) :
    Active X q s ↔ X.Active q.label s := by
  obtain ⟨W,hw,sub,_⟩ := descendant h.2.1.node hv he (h.original hit).1 ht
  refine ⟨fun ha => (h.original ha).2, fun ha => ?_⟩
  obtain ⟨i,d,U,_|C⟩ := q
  · exact ⟨(child_step hw).times (sub hs),ha⟩
  · obtain rfl := child_unique hw h.2.2.2.2.1 (sub ht) hit
    exact sub hs

theorem Valid.endpoint (h : Valid X α a R p q)
    (root : ∀ i ∈ R.jobs, X.start i ∈ R.times) (ha : 0 < a)
    (hv : V ∈ level X α a R e) (he : q.depth < e) (hn : V.times.Nonempty)
    (ht : t ∈ V.times) (hit : Active X q t) :
    Active X q (V.times.min' hn) ∨ Active X q (V.times.max' hn) := by
  rw [h.agrees hv he ht hit (min'_mem _ _),h.agrees hv he ht hit (max'_mem _ _)]
  exact h.2.1.endpoint root ha hv he hn ⟨t,ht,(h.original hit).2⟩

theorem Valid.span (h : Valid X α a R p q) (B : Finset ℚ)
    (touch : ∀ s ∈ B, ∃ t, InUnit (marks X α q.node) s t ∧ Active X q t) :
    B.card ≤ 3 := by
  obtain ⟨i,d,U,_|V⟩ := q
  · apply short_span X (i := i) (M := marks X α U) h.2.2 B
    intro s hs
    obtain ⟨t,hu,ht⟩ := touch s hs
    exact ⟨t,hu,ht.2⟩
  · obtain ⟨r,k,rfl⟩ := (mem_children.mp (show V ∈ children X α a U from h.2.2.2.2.1)).2
    have sub : B ⊆ {r} := by
      intro s hs
      obtain ⟨t,hu,ht⟩ := touch s hs
      exact mem_singleton.mpr (hu.unique ((mem_slots X).mp ht).2.1)
    exact (card_le_card sub).trans (by simp)

theorem virtual_iff (hu : U ∈ level X α a R d) (hd : d+1 < p)
    (hv : V ∈ children X α a U) :
    Valid X α a R p ⟨i,d,U,some V⟩ ↔
      i ∈ U.jobs ∧ Long X (marks X α U) i ∧ ∀ t ∈ V.times, X.Active i t := by
  exact ⟨fun h => ⟨h.2.1.job,h.2.2.2.1,h.2.2.2.2.2⟩,
    fun ⟨hi,hl,hc⟩ => ⟨by exact Nat.lt_of_succ_lt hd,long_owner hu hi hl,hd,hl,hv,hc⟩⟩

noncomputable def family (X : Instance ι) (α a : ℚ) (R : Node ι) (p : ℕ) :
    Finset (Ranked ι) := by
  classical
  exact ((range p).biUnion fun d =>
    (level X α a R d).biUnion fun U =>
      U.jobs.biUnion fun i =>
        insert (Ranked.mk i d U none) ((children X α a U).image fun V =>
          Ranked.mk i d U (some V))).filter (Valid X α a R p)

@[simp] theorem mem_family : q ∈ family X α a R p ↔ Valid X α a R p q := by
  classical
  unfold family
  rw [mem_filter,and_iff_right_of_imp]
  intro h
  obtain ⟨i,d,U,_|V⟩ := q
  · exact mem_biUnion.mpr ⟨d,mem_range.mpr h.1,mem_biUnion.mpr
      ⟨U,h.2.1.node,mem_biUnion.mpr ⟨i,h.2.1.job,mem_insert_self _ _⟩⟩⟩
  · exact mem_biUnion.mpr ⟨d,mem_range.mpr h.1,mem_biUnion.mpr
      ⟨U,h.2.1.node,mem_biUnion.mpr ⟨i,h.2.1.job,mem_insert_of_mem
        (mem_image.mpr ⟨V,h.2.2.2.2.1,rfl⟩)⟩⟩⟩

end Ranked
end DSA.Time
