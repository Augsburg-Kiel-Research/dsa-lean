/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PropagationCover

@[expose] public section

/-!
# One removal round

The union of the path covers contains all starting intervals. Any
surviving interval loses a covering interval at every point, including
its right endpoint unless that endpoint is among the new cuts.
-/
namespace DSA.Project
open Finset
open scoped Classical
noncomputable section

variable {F S A B : Finset Seg} {i j r : ℕ} {I J : Seg} {L U : ℚ} {q : ℕ} {x : ℚ}

theorem endpoints_mono (h : A ⊆ B) : endpoints A ⊆ endpoints B :=
  union_subset_union (image_mono _ h) (image_mono _ h)

theorem endpoints_size (A : Finset Seg) : (endpoints A).card ≤ 2*A.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

theorem protects_all (h : Valid F L U q) (hs : S ⊆ F) (hr : F ⊆ ball F S r) :
    ∃ A : Finset Seg, A ⊆ F ∧ S ⊆ A ∧ A.card ≤ S.card*(2*r+1) ∧ Protects A F := by
  choose T ht hi hc hp using fun I : ↥S => protects_one h (hs I.property) r
  let W := univ.biUnion T
  have he (I : ↥S) : T I ⊆ W := fun K hk => mem_biUnion.mpr ⟨I,mem_univ _,hk⟩
  refine ⟨W,biUnion_subset.mpr (fun I _ => ht I),fun K hk => he ⟨K,hk⟩ (hi _),?_,?_⟩
  · apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) (f := fun I => (T I).card) (g := fun _ => 2*r+1)
      (fun i _ => hc i)
  · intro x hx J hj hl
    obtain ⟨I,hi,hu⟩ := root (hr hj)
    obtain ⟨ha,hb⟩ := hp ⟨I,hi⟩ x (hx.sub (he _)) J hu hl
    exact ⟨ha,fun g => endpoints_mono (he _) (hb g)⟩

def Counts (A F : Finset Seg) (n : ℕ) :=
  ∀ J ∈ F \ A, ∀ x, J.1 ≤ x → x ≤ J.2 → (x < J.2 ∨ x ∉ endpoints A) → n ≤ depth A x

theorem Protects.count (h : Protects A F) : Counts A F 1 := by
  intro J hj x hl hu ht
  apply card_pos.mpr
  by_contra hn
  have hh : Miss A x := fun K hk he => hn ⟨K,mem_filter.mpr ⟨hk,he⟩⟩
  obtain ⟨he,hc⟩ := h x hh J (mem_sdiff.mp hj).1 hl
  exact ht.elim (not_lt.mpr he) (fun h => h (hc (le_antisymm he hu)))

theorem depth_union (hd : Disjoint A B) (x : ℚ) :
    depth (A ∪ B) x = depth A x + depth B x := by
  rw [depth,filter_union,card_union_of_disjoint
    (hd.mono (filter_subset _ _) (filter_subset _ _))]
  rfl

theorem Counts.combine (h : Counts A F 1) (g : Counts B (F \ A) i) (hd : Disjoint A B) :
    Counts (A ∪ B) F (i+1) := by
  intro J hj x hl hu ht
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  have ha := mem_sdiff.mpr ⟨hj,fun ha => hn (mem_union_left B ha)⟩
  have hb := mem_sdiff.mpr ⟨ha,fun hb => hn (mem_union_right A hb)⟩
  rw [depth_union hd,add_comm (depth A x)]
  exact Nat.add_le_add (g J hb x hl hu (ht.imp_right
    (fun hx he => hx (endpoints_mono subset_union_right he)))) (h J ha x hl hu (ht.imp_right
    (fun hx he => hx (endpoints_mono subset_union_left he))))

end
end DSA.Project
