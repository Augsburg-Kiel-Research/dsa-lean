/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinEvenGrid

@[expose] public section

/-!
# Grouping consecutive arrivals into rows of two

Pair units with a common departure, and bound the number of active
pairs whose later member has yet to arrive. Give the resulting
containers and the fillers one interval color each.
-/

namespace DSA.Join.Phases.Schedule
open Finset
open scoped Classical

variable {α β : Type} [Fintype α] [Fintype β] {m R L : ℕ} {T : Schedule α m R}

structure Lanes (T : Schedule α m R) (β : Type) [Fintype β] (L : ℕ) where
  first : β → α
  last : β → α
  lane : α → β
  left : Function.Injective first
  right : Function.Injective last
  disjoint : ∀ i j, first i ≠ last j
  covers : ∀ i, i = first (lane i) ∨ i = last (lane i)
  order : ∀ i, T.start (first i) ≤ T.start (last i)
  ends : ∀ i, T.stop (first i) = T.stop (last i)
  gap : ∀ s, (univ.filter fun i => T.start (first i) ≤ s ∧ s < T.start (last i)).card ≤ L

namespace Lanes
variable (A : T.Lanes β L)

theorem occupied (s : ℕ) :
    2*(univ.filter fun i => A.first i ∈ T.live s).card ≤ (T.live s).card + L := by
  let F := univ.filter fun i => A.first i ∈ T.live s
  let G := univ.filter fun i => A.last i ∈ T.live s
  have hd : Disjoint (F.image A.first) (G.image A.last) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    exact A.disjoint i j hj.symm
  have hs : F.image A.first ∪ G.image A.last ⊆ T.live s := by
    intro x hx
    rcases mem_union.mp hx with hx|hx <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx <;>
      exact (mem_filter.mp hi).2
  have hh := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injective _ A.left,
    card_image_of_injective _ A.right] at hh
  have hu : F ⊆ G ∪ (univ.filter fun i => T.start (A.first i) ≤ s ∧
      s < T.start (A.last i)) := by
    intro i hi
    obtain ⟨hl,hr⟩ := T.mem_live.mp (mem_filter.mp hi).2
    rcases le_or_gt (T.start (A.last i)) s with ht|ht
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,T.mem_live.mpr
        ⟨ht,by rwa [← A.ends]⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hl,ht⟩)
  have hc := (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left (A.gap s) _))
  change 2*F.card ≤ _
  omega

def representative : β ⊕ T.Pair → T.Padded :=
  Sum.elim (fun i => .inl (A.first i)) (fun p => .inr (.inl p))

def containers : Instance (β ⊕ T.Pair) where
  start i := T.joined.start (A.representative i)
  stop i := T.joined.stop (A.representative i)
  height _ := 1
  valid _ := T.joined.valid _
  pos _ := zero_lt_one

theorem occupied_load (s : Fin (R*m+1)) :
    A.containers.load s ≤ (((T.peak+L)/2 : ℕ) : ℚ) := by
  rw [Instance.load,Instance.live,sum_filter,Fintype.sum_sum_type]
  have hu (i : β) : A.containers.Active (.inl i) s ↔ A.first i ∈ T.live s :=
    T.unit_active _ _
  have hp (p : T.Pair) : A.containers.Active (.inr p) s ↔ p.1.val = s.val :=
    T.pair_active _ _
  have he (i) : A.containers.height i = 1 := rfl
  simp only [hu,hp,he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,T.filler_count]
  have hh := A.occupied s
  have hl := T.live_le s
  exact_mod_cast (show (univ.filter fun i => A.first i ∈ T.live s).card + T.fill s ≤
    (T.peak+L)/2 by unfold fill; omega)

theorem capacity : A.containers.peak ≤ (((T.peak+L)/2 : ℕ) : ℚ) := by
  rw [Instance.peak]
  apply max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl|hs
  · exact Nat.cast_nonneg _
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact A.occupied_load ⟨_,T.window (A.representative i)⟩

def dest : T.Padded → β ⊕ T.Pair :=
  Sum.elim (fun i => .inl (A.lane i)) (Sum.elim Sum.inr Empty.elim)

noncomputable def offset : T.Padded → ℕ :=
  Sum.elim (fun i => if i = A.first (A.lane i) then 0 else 1) (fun _ => 0)

theorem inside (i) :
    A.containers.start (A.dest i) ≤ T.joined.start i ∧
    T.joined.stop i ≤ A.containers.stop (A.dest i) := by
  rcases i with i|i|i
  · suffices T.start (A.first (A.lane i)) ≤ T.start i ∧ T.stop i ≤ T.stop (A.first (A.lane i)) by
      change ((T.start (A.first (A.lane i)):ℕ):ℚ) ≤ T.start i ∧
        ((T.stop i:ℕ):ℚ) ≤ T.stop (A.first (A.lane i))
      exact_mod_cast this
    rcases A.covers i with h|h
    · exact ⟨(congrArg T.start h).ge,(congrArg T.stop h).le⟩
    · exact ⟨(A.order _).trans_eq (congrArg T.start h.symm),
        ((congrArg T.stop h).trans (A.ends _).symm).le⟩
  · exact ⟨le_rfl,le_rfl⟩
  · exact i.elim

theorem fits (i) : A.offset i + T.height i ≤ 2 := by
  rcases i with i|i|i
  · simp [offset,height]; split <;> decide
  · exact le_rfl
  · exact i.elim

theorem common (i j) (hn : i ≠ j) (he : A.dest i = A.dest j) :
    A.offset i + T.height i ≤ A.offset j ∨ A.offset j + T.height j ≤ A.offset i := by
  rcases i with i|i|i <;> rcases j with j|j|j <;> try exact i.elim
  all_goals try exact j.elim
  all_goals simp [dest] at he
  · have hi := A.covers i
    rw [he] at hi
    simp [offset,height,he]
    split <;> split <;> try decide
    all_goals have hj := A.covers j; simp at hn; grind
  · exact False.elim (hn (by rw [he]))

include A in
theorem placement : T.EvenPlacement ((T.peak+L : ℕ) : ℝ) := by
  obtain ⟨c,hc,hn⟩ := A.containers.coloring univ ((T.peak+L)/2)
    (A.containers.card_live_le (fun _ => le_rfl) A.capacity)
  let z (i : T.Padded) := 2*c (A.dest i) + A.offset i
  have ht (i) : z i + T.height i ≤ T.peak+L := by
    have := A.fits i
    have := hc (A.dest i) (mem_univ _)
    unfold z
    omega
  have hs (i j) (he : i ≠ j) (hm : T.joined.Meet i j) :
      z i + T.height i ≤ z j ∨ z j + T.height j ≤ z i := by
    by_cases hd : A.dest i = A.dest j
    · have hh := A.common i j he hd
      unfold z
      rw [hd]
      omega
    · have hh : A.containers.Meet (A.dest i) (A.dest j) :=
        ⟨((A.inside i).1.trans_lt hm.1).trans_le (A.inside j).2,
         ((A.inside j).1.trans_lt hm.2).trans_le (A.inside i).2⟩
      have := hn _ (mem_univ _) _ (mem_univ _) hd hh
      have := A.fits i
      have := A.fits j
      unfold z
      omega
  have step (i : T.Padded) (k : ℕ) (hk : z i + T.height i ≤ k) :
      (z i : ℝ) + T.joined.height i ≤ k := by
    change (z i : ℝ) + ((T.height i : ℚ):ℝ) ≤ k
    exact_mod_cast hk
  refine ⟨fun i => (z i:ℝ),⟨Nat.cast_nonneg _,fun _ => Nat.cast_nonneg _,
    fun i => step i _ (ht i),fun i j he hm => (hs i j he hm).imp (step i _) (step j _)⟩,?_⟩
  intro p
  exact ⟨c (.inr p),by simp [z,dest,offset]⟩

end Lanes
end DSA.Join.Phases.Schedule
