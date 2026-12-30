/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityPoints

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

variable {ι : Type} [Fintype ι] {H : ℕ} {B : Grid.Band ι H}
  {A R S X Y G : Finset ℕ} {c : Bool} {d : ℕ} {lo hi : ℕ → ℕ}

def Swap (B : Grid.Band ι H) (c : Bool) (d L U : ℕ) (A R S X Y : Finset ℕ) :=
  ∃ l u x P Q, L ≤ l ∧ u ≤ U ∧ Within B l u ∧ Gain c d l u x P Q ∧
    Ico l u ∩ A = {x} ∧ Quiet l u R ∧ Quiet l u S ∧ P ⊆ X ∧ Q ⊆ Y

private theorem quiet_union {l u m n : ℕ}
    (h : Quiet l u R) (k : S ⊆ Ico m n) (apart : n ≤ l ∨ u ≤ m) :
    Quiet l u (R ∪ S) := by
  intro t ht
  rcases mem_union.mp ht with hr|hs
  · exact h t hr
  · have := mem_Ico.mp (k hs)
    omega

/-- Each selected interval keeps its old contribution and earns d.
Outside these intervals, deleting all old heads suffices. -/
theorem simultaneous (sub : R ⊆ X) (sub' : S ⊆ Y)
    (apart : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (ok : ∀ i ∈ G, Swap B c d (lo i) (hi i) A R S X Y) :
    points B c (R ∪ A) S + G.card*(d+1) ≤ points B c X Y + A.card := by
  induction G using Finset.induction_on generalizing A R S with
  | empty =>
    simp only [card_empty,zero_mul,add_zero]
    exact (discard _).trans (Nat.add_le_add_right (points_mono sub sub') _)
  | @insert i G hn ih =>
    have mi := mem_insert_self i G
    have mg : G ⊆ insert i G := subset_insert i G
    obtain ⟨l,u,x,P,Q,hl,hu,w,g,one,h,k,px,qy⟩ := ok i mi
    have hx : x ∈ A := (mem_inter.mp (show x ∈ Ico l u ∩ A from
      one.symm ▸ mem_singleton_self x)).2
    have hx' := mem_Ico.mp g.start
    have qr : Quiet l u (R ∪ A.erase x) := by
      intro t ht
      rcases mem_union.mp ht with hr|hs
      · exact h t hr
      · by_contra! no
        have m := mem_inter.mpr ⟨show t ∈ Ico l u from mem_Ico.mpr (by omega),(mem_erase.mp hs).2⟩
        rw [one] at m
        exact (mem_erase.mp hs).1 (mem_singleton.mp m)
    have step := g.lift w qr k
    rw [← union_insert,insert_erase hx,
      union_right_comm R (A.erase x)] at step
    have rest : ∀ j ∈ G, Swap B c d (lo j) (hi j) (A.erase x) (R ∪ P) (S ∪ Q) X Y := by
      intro j hj
      have := apart i mi j (mg hj) (by rintro rfl; contradiction)
      obtain ⟨m,n,y,U,V,hm,hn',w',g',one',h',k',ux,vy⟩ := ok j (mg hj)
      refine ⟨m,n,y,U,V,hm,hn',w',g',?_,quiet_union h' g.left (by omega),
        quiet_union k' g.right (by omega),ux,vy⟩
      rw [← one']
      ext t
      simp only [mem_inter,mem_Ico,mem_erase]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,by omega,h.2⟩
    have tail := ih (union_subset sub px) (union_subset sub' qy)
      (fun a ha b hb => apart a (mg ha) b (mg hb)) rest
    have := card_erase_add_one hx
    rw [card_insert_of_notMem hn, Nat.succ_mul]
    omega

end DSA.Hardness.Arity
