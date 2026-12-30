/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinLead

@[expose] public section

/-!
# Discrete balancing with bounded departures from alternation

Use one label for each short alternating length. Long alternating
faces have the cone labels of the previous file whenever balancing
fails. The two sets of labels together would violate Tucker's lemma.
This proves the finite conclusion needed in Step 2 of alternating rows
without invoking a topological existence theorem.
-/

namespace DSA.Join.Tucker
open Finset
open scoped Classical

variable {m n : ℕ} {S T : Face} {w : Rows m} {v u : Vertex}

def Tag (n : ℕ) (w : Rows m) (S : Face) (v : Vertex) :=
  (Lead n w S v ∧ n ≤ longest n S + m) ∨
    (v = (m+(longest n S-1), (head S).2) ∧ longest n S + m < n)

theorem Tag.range (h : Tag n w S v) (hs : Legal n S) (hm : m < n) :
    v.1 < n-1 := by
  rcases h with ⟨hl,_⟩|⟨rfl,hl⟩
  · have := hl.range
    omega
  · have := length_pos hs
    dsimp
    omega

theorem Tag.reverse (h : Tag n w S v) (hs : Legal n S) : Tag n w (rev S) (opp v) := by
  unfold Tag
  rw [length_reverse hs,head_rev hs.live hs.valid]
  rcases h with ⟨hl,hu⟩|⟨rfl,hl⟩
  · exact Or.inl ⟨hl.reverse,hu⟩
  · exact Or.inr ⟨rfl,hl⟩

theorem Tag.unique (h : Tag n w S v) (g : Tag n w S u) : v = u := by
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases g with ⟨g₁,g₂⟩|⟨g₁,g₂⟩
  · exact h₁.unique g₁
  · omega
  · omega
  · exact h₁.trans g₁.symm

theorem Tag.consistent (h : Tag n w S v) (g : Tag n w T u)
    (hs : Legal n S) (ht : Legal n T) (hi : S ⊆ T) : opp v ≠ u := by
  rcases h with ⟨h₁,_⟩|⟨rfl,_⟩ <;> rcases g with ⟨g₁,_⟩|⟨rfl,_⟩
  · exact h₁.consistent g₁ hi
  · intro he
    have hu : v.1 = m+(longest n T-1) := congrArg Prod.fst he
    have := h₁.range
    omega
  · intro he
    have hu : m+(longest n S-1) = u.1 := congrArg Prod.fst he
    have := g₁.range
    omega
  · intro he
    have hu : m+(longest n S-1) = m+(longest n T-1) := congrArg Prod.fst he
    have h₁ := length_pos hs
    have h₂ := length_pos ht
    have hh := initial_mono hs ht hi (by omega)
    simp [opp,hh] at he

theorem balance (n : ℕ) (w : Rows m) : Solution n w := by
  by_cases hm : n ≤ m
  · refine ⟨fun _ => true,by omega,fun a ha => sum_nonneg (fun j hj => ?_)⟩
    simpa [weight] using ha j (mem_range.mp hj)
  by_contra hf
  have hex : ∀ S, ∃ v, Legal n S → Tag n w S v := by
    intro S
    by_cases hs : Legal n S
    · rcases le_or_gt n (longest n S + m) with hl|hl
      · obtain ⟨v,hv⟩ := make_lead hs.valid (cone_of_failure hs hl hf)
        exact ⟨v,fun _ => Or.inl ⟨hv,hl⟩⟩
      · exact ⟨_,fun _ => Or.inr ⟨rfl,hl⟩⟩
    · exact ⟨(0,true),fun h => False.elim (hs h)⟩
  choose f hg using hex
  have ht : Labeling n (n-1) f :=
    ⟨fun S h => (hg S h).range h (lt_of_not_ge hm),
     fun S h => (hg _ h.reverse).unique ((hg _ h).reverse h),
     fun S T hs ht hi => (hg S hs).consistent (hg T ht) hs ht hi⟩
  have := ht.dimension
  omega

end DSA.Join.Tucker
