/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupCohortRAMAuxSpec

@[expose] public section

namespace DSA.RAM.Grouping.AuxCatalogue
open Exact Exact.Term
open scoped DSA.RAM.Block
open Box Box.Auxiliary

variable {ι : Type} {X : Instance ι} {S : Finset ι} {r : ι → ℕ}
    {i j k : ι} {xs ys zs : List ι}

variable {C : Label X S r} {p q : Packet X S r} {ps : List (Packet X S r)} {v : ℚ}


/-! Correctness of the scan for a single component. It suffices to
remember the rightmost endpoint reached in the current component.
At a gap, every edge of a connecting path would have to remain
entirely on one side of the gap. -/

structure High (X : Instance ι) (xs : List ι) (v : ℚ) : Prop where
  mem : ∃ i ∈ xs, X.stop i = v
  le : ∀ i ∈ xs, X.stop i ≤ v

theorem High.one (X : Instance ι) (i : ι) : High X [i] (X.stop i) :=
  ⟨⟨i,by simp,rfl⟩,by simp⟩

theorem High.push (h : High X xs v) (i : ι) : High X (xs ++ [i]) (max v (X.stop i)) := by
  constructor
  · rcases le_total v (X.stop i) with h'|h'
    · exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),(max_eq_right h').symm⟩
    · obtain ⟨j,hj,he⟩ := h.mem
      exact ⟨_,List.mem_append_left _ hj,he.trans (max_eq_left h').symm⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj|hj
    · exact (h.le _ hj).trans (le_max_left ..)
    · rw [List.mem_singleton.mp hj]; exact le_max_right ..

theorem Packet.first (he : p.members = i :: ys) : ∀ j ∈ p.members, X.start i ≤ X.start j := by
  have hh := p.order
  rw [he,List.pairwise_cons] at hh
  intro j hj
  have hr := p.row (show i ∈ p.members by simp [he]) hj
  rw [he,List.mem_cons] at hj
  exact hj.elim (fun h => h ▸ le_rfl) (fun h => (hh.1 j h).start hr)

theorem Packet.left (he : p.members = i :: ys) :
    (onHulls X).start p.label.val.toList = X.start i := by
  have hi := p.mem.mp (show i ∈ p.members by simp [he])
  have hn := List.ne_nil_of_mem (Finset.mem_toList.mpr hi)
  have hh := (endpoints_iff X hn ((onHulls X).start p.label.val.toList)).1.mp le_rfl
  obtain ⟨j,hj,hj'⟩ := hh
  exact le_antisymm ((endpoints_iff X hn _).1.mpr ⟨_,Finset.mem_toList.mpr hi,le_rfl⟩)
    ((first he _ (p.mem.mpr (Finset.mem_toList.mp hj))).trans hj')

theorem Packet.right (hv : High X (i :: p.members) v) (hi : i ∈ p.members) :
    (onHulls X).stop p.label.val.toList = v := by
  have hn := List.ne_nil_of_mem (Finset.mem_toList.mpr (p.mem.mp hi))
  have hh (t : ℚ) : t < (onHulls X).stop p.label.val.toList ↔ t < v := by
    rw [(endpoints_iff X hn _).2]
    constructor
    · rintro ⟨j,hj,ht⟩
      exact ht.trans_le (hv.le j (List.mem_cons_of_mem _ (p.mem.mpr (Finset.mem_toList.mp hj))))
    · intro ht
      obtain ⟨j,hj,rfl⟩ := hv.mem
      have hj' := (List.mem_cons.mp hj).elim (fun e => e ▸ hi) id
      exact ⟨_,Finset.mem_toList.mpr (p.mem.mp hj'),ht⟩
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((hh _).mp h))
    (le_of_not_gt fun h => lt_irrefl _ ((hh _).mpr h))

theorem Packet.overlap (he : p.members = xs ++ j :: ys) (hx : xs ≠ [])
    (hv : ∀ i ∈ xs, X.stop i ≤ v) : X.start j < v := by
  by_contra! h
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hx
  have ha' : a ∈ p.members := he ▸ List.mem_append_left _ ha
  have hj : j ∈ p.members := by simp [he]
  have ho := p.order
  rw [he,List.pairwise_append] at ho
  have hh (b : ι) (hb : b ∈ p.members) : X.stop b ≤ v ∨ v ≤ X.start b := by
    have hr := p.row hj hb
    rw [he,List.mem_append,List.mem_cons] at hb
    rcases hb with hb|rfl|hb
    · exact Or.inl (hv _ hb)
    · exact Or.inr h
    · exact Or.inr (h.trans (((List.pairwise_cons.mp ho.2.1).1 _ hb).start hr))
  have hc := component_linked p.label.property (p.mem.mp ha') (p.mem.mp hj)
  suffices hu : X.stop j ≤ v from (X.valid j).not_ge (hu.trans h)
  clear h hj he ho
  unfold connected at hc
  induction hc with
  | refl => exact hv _ ha
  | @tail b c hbc hl ih =>
    have hc : c ∈ p.label.val := by
      rw [← (component_of p.label.property (p.mem.mp ha')).2]
      exact mem_component.mpr ⟨hl.2.1,hbc.tail hl⟩
    exact (hh c (p.mem.mpr hc)).resolve_right (not_le.mpr (hl.2.2.2.2.trans_le ih))

theorem Packet.next (he : p.members = xs ++ j :: ys) (hi : p.members = i :: zs)
    (hv : High X (i :: xs) v) : r i = r j ∧ X.start j < v := by
  refine ⟨p.row (by simp [hi]) (by simp [he]),?_⟩
  by_cases hn : xs = []
  · subst xs
    simp only [List.nil_append,hi,List.cons.injEq] at he
    rw [← he.1]
    exact (X.valid i).trans_le (hv.le _ (List.mem_cons_self ..))
  · exact overlap he hn (fun i h => hv.le i (List.mem_cons_of_mem _ h))

theorem Packet.boundary (hi : i ∈ p.members) (hv : High X (i :: p.members) v)
    (hj : j ∈ S) (hne : j ∉ p.members) (ho : ∀ k ∈ p.members, Earlier X r k j) :
    ¬ (r i = r j ∧ X.start j < v) := by
  rintro ⟨hr,ht⟩
  obtain ⟨k,hk,rfl⟩ := hv.mem
  have hk' : k ∈ p.members := (List.mem_cons.mp hk).elim (fun e => e ▸ hi) id
  have hr' := (p.row hk' hi).trans hr
  have hm := X.meet_of_active (i := k) ⟨(ho k hk').start hr',ht⟩ (X.active_start j)
  have he := join_if_meet p.label.property (mem_components.mpr ⟨j,hj,rfl⟩) (p.mem.mp hk')
    (component_self X r hj) hr' hm
  exact hne (p.mem.mpr (by rw [he];exact component_self X r hj))

end DSA.RAM.Grouping.AuxCatalogue
