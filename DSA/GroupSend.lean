/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCarry

@[expose] public section

namespace DSA.RAM.Grouping
open DSA.Box DSA.Box.Auxiliary DSA.Box.Ordinary Finset
open DSA.Machine DSA.Machine.Tiny DSA.Machine.Tiny.Forest

variable {ι : Type} {X : Instance ι} {τ a b m : ℚ} {A S : Finset ι}
    {k l : ℕ} {f g : ι → ℕ} {D E : ℚ → Prop}

variable [DecidableEq ι] {h : History ι} {rs : List ι}

theorem partition_old (he : ∀ t, E t → D t) (hd : Disjoint A S) (hn : ∃ t, E t) :
    persistent X E (A ∪ S) = persistent X D A ∪
          persistent X E (changing X A D ∪ S) ∧
    Disjoint (persistent X D A) (persistent X E (changing X A D ∪ S)) ∧
    changing X (A ∪ S) E = changing X (changing X A D ∪ S) E := by
  obtain ⟨t,ht⟩ := hn
  · refine ⟨?_,?_,?_⟩
    · ext i
      have hp : (∀ s, D s → X.Active i s) → ∀ s, E s → X.Active i s :=
        fun h s hs => h s (he _ hs)
      have hq : (∀ s, E s → X.Active i s) → ∃ s, D s ∧ X.Active i s :=
        fun h => ⟨t,he _ ht,h _ ht⟩
      simp only [mem_union,mem_persistent,mem_changing,mem_touching]
      grind only
    · intro s hs ht' i hi
      have h₁ := mem_persistent.mp (hs hi)
      have h₂ := (mem_persistent.mp (ht' hi)).1
      exact False.elim ((mem_changing.mp ((mem_union.mp h₂).resolve_right
        (disjoint_left.mp hd h₁.1))).2 h₁.2)
    · ext i
      have hp : (∀ s, D s → X.Active i s) → ∀ s, E s → X.Active i s :=
        fun h s hs => h s (he _ hs)
      have hq : (∃ s, E s ∧ X.Active i s) → ∃ s, D s ∧ X.Active i s :=
        fun ⟨s,hs,hi⟩ => ⟨s,he _ hs,hi⟩
      simp only [mem_union,mem_changing,mem_touching]
      grind only


theorem Represents.send (hh : Represents X D A f h) (hd : Disjoint A rs.toFinset)
    (hr : rs.Nodup) (he : ∀ t, span a b t → D t) (hab : a < b)
    (hold : ∀ i ∈ A, g i = f i) :
    Represents X (span a b) (A ∪ rs.toFinset) g (h.send X g rs a b) := by
  have hn : (h.moving ++ rs).Nodup := by
    refine List.nodup_append.mpr ⟨hh.nodup,hr,?_⟩
    intro i hi j hj hij
    subst j
    have hc : i ∈ changing X A D := hh.exact_set ▸ List.mem_toFinset.mpr hi
    exact disjoint_left.mp hd (mem_touching.mp (mem_changing.mp hc).1).1
      (List.mem_toFinset.mpr hj)
  have heq : (h.moving ++ rs).toFinset = changing X A D ∪ rs.toFinset := by
    rw [List.toFinset_append,hh.exact_set]
  obtain ⟨hp,hdis,hc⟩ := partition_old (X := X) he hd ⟨a,le_rfl,hab⟩
  refine ⟨hn.filter _,?_,?_⟩
  · simp only [History.send,List.toFinset_filter,heq,hc]
    ext i
    simp only [mem_filter,moves_iff hab,mem_changing,mem_touching,and_assoc]
  · intro j
    have ha : added X.height (persistent X D A) g j = added X.height (persistent X D A) f j := by
      exact sum_congr rfl fun i hi => by rw [hold i (mem_persistent.mp hi).1]
    have hf : ((h.moving ++ rs).filter (fixed X a b)).toFinset =
        persistent X (span a b) (changing X A D ∪ rs.toFinset) := by
      rw [List.toFinset_filter,heq]
      ext i
      simp only [mem_filter,fixed_iff hab,mem_persistent]
    simp only [History.send,collect_eq _ (hn.filter _),hf,hp,hh.exact_mass,← ha]
    rw [added,added,added,sum_union hdis]

end DSA.RAM.Grouping
