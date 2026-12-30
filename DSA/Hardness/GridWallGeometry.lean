/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.GridWallCount

@[expose] public section

/-!
## Boundaries forced by two retained walls

Consider the width-four initial and long final blocks, in unit positions.
The row and column of a retained wall are determined by its two blocks.
A run of four parent positions away from defects would therefore force
two overlapping final blocks. We need no assumption on vacancies in
the final slot.
-/

namespace DSA.Hardness.Grid.WallGeometry
open Finset

variable {B C J : Type} {H N D E : ℕ}

def hits (x : B → ℕ) (w : C → ℕ) (R : Finset C) (i : B) : Finset C :=
  R.filter (fun c => w c ∈ Ico (x i) (x i+4))

structure Survey (B C J : Type) (H : ℕ) where
  x : B → ℕ
  z : J → ℕ
  w : C → ℕ
  R : Finset C
  x_top : ∀ i, x i+4 ≤ H
  x_sep : ∀ i j, i ≠ j → Spacing.Separate (x i) 4 (x j) 4
  z_sep : ∀ i j, i ≠ j → Spacing.Separate (z i) 4 (z j) 4
  before : ∀ c ∈ R, ∃ i, w c ∈ Ico (x i) (x i+4)
  after : ∀ c ∈ R, ∃ j, w c ∈ Ico (z j) (z j+4)
  unique : ∀ i, ∀ c ∈ hits x w R i, ∀ d ∈ hits x w R i, ∀ j,
    w c ∈ Ico (z j) (z j+4) → w d ∈ Ico (z j) (z j+4) → c = d

namespace Survey

variable (s : Survey B C J H)

def inside (i : B) := hits s.x s.w s.R i

private theorem few (i : B) : (s.inside i).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  obtain ⟨j,hj⟩ := s.after a (mem_filter.mp ha).1
  obtain ⟨k,hk⟩ := s.after b (mem_filter.mp hb).1
  obtain ⟨l,hl⟩ := s.after c (mem_filter.mp hc).1
  have jk := s.z_sep j k (by rintro rfl; exact ab (s.unique i a ha b hb j hj hk))
  have jl := s.z_sep j l (by rintro rfl; exact ac (s.unique i a ha c hc j hj hl))
  have kl := s.z_sep k l (by rintro rfl; exact bc (s.unique i b hb c hc k hk hl))
  have := mem_Ico.mp (mem_filter.mp ha).2
  have := mem_Ico.mp (mem_filter.mp hb).2
  have := mem_Ico.mp (mem_filter.mp hc).2
  simp only [mem_Ico, Spacing.Separate] at hj hk hl jk jl kl
  omega

variable [Fintype B]

def good := univ.filter (fun i => (s.inside i).card = 2)

private theorem plenty (blocks : Fintype.card B = N) (retained : 2*N - s.R.card ≤ E) :
    N - s.good.card ≤ E := by
  classical
  have sub : s.R ⊆ univ.biUnion s.inside := by
    intro c hc
    obtain ⟨i,hi⟩ := s.before c hc
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hc,hi⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have places (i : B) :
      (s.inside i).card ≤ 1 + (if (s.inside i).card = 2 then 1 else 0) := by
    have := s.few i
    split <;> omega
  have h := le.trans (sum_le_sum (fun i _ => places i))
  rw [sum_add_distrib, sum_const, card_univ, blocks, smul_eq_mul] at h
  rw [good, card_eq_sum_ones, sum_filter]
  omega

/-- Two walls inside one good block, with distinct final blocks. -/
private theorem ends (i : B) (hi : i ∈ s.good) :
    ∃ a b j k, a ∈ s.R ∧ b ∈ s.R ∧ s.x i ≤ s.w a ∧ s.w a < s.w b ∧ s.w b < s.x i+4 ∧
      s.z j ≤ s.w a ∧ s.w a < s.z j+4 ∧ s.z k ≤ s.w b ∧ s.w b < s.z k+4 ∧ s.z j+4 ≤ s.z k := by
  classical
  obtain ⟨a,b,ne,h⟩ := card_eq_two.mp (mem_filter.mp hi).2
  have ha : a ∈ s.inside i := by rw [h]; simp
  have hb : b ∈ s.inside i := by rw [h]; simp
  obtain ⟨ra,wa⟩ := mem_filter.mp ha
  obtain ⟨rb,wb⟩ := mem_filter.mp hb
  obtain ⟨j,hj⟩ := s.after a ra
  obtain ⟨k,hk⟩ := s.after b rb
  have jk := s.z_sep j k (by rintro rfl; exact ne (s.unique i a ha b hb j hj hk))
  simp only [mem_Ico] at wa wb hj hk
  rcases jk with hw|hw
  · exact ⟨a,b,j,k,ra,rb,wa.1,by omega,wb.2,hj.1,hj.2,hk.1,hk.2,hw⟩
  · exact ⟨b,a,k,j,rb,ra,wb.1,by omega,wa.2,hk.1,hk.2,hj.1,hj.2,hw⟩

private theorem clash (p : ℕ) (clear : ∀ c ∈ s.R, s.w c < p ∨ p+4 ≤ s.w c)
    {i j : B} (hi : i ∈ s.good) (hj : j ∈ s.good)
    (cov : ∀ t, p ≤ t → t < p+4 → ∃ k, t ∈ Ico (s.x k) (s.x k+4))
    (left : p ∈ Ico (s.x i) (s.x i+4)) (right : p+3 ∈ Ico (s.x j) (s.x j+4)) : False := by
  obtain ⟨a,b,_,l,ra,rb,ia,ab,ib,_,ar,lb,_,al⟩ := s.ends i hi
  obtain ⟨c,d,r,_,rc,rd,jc,cd,jd,_,cr,dl,_,dr⟩ := s.ends j hj
  have := clear a ra
  have := clear b rb
  have := clear c rc
  have := clear d rd
  simp only [mem_Ico] at left right
  have il : s.x i+2 ≤ p := by omega
  have jr : p+4 ≤ s.x j+2 := by omega
  have ne : i ≠ j := by rintro rfl; omega
  have sep := s.x_sep i j ne
  unfold Spacing.Separate at sep
  have touch : s.x i+4 = s.x j := by
    obtain ⟨k,hk⟩ := cov (s.x i+4) (by omega) (by omega)
    rw [mem_Ico] at hk
    have ik := s.x_sep i k (by rintro rfl; omega)
    by_cases kj : k = j
    · subst k; omega
    have jk := s.x_sep j k (Ne.symm kj)
    unfold Spacing.Separate at ik jk
    omega
  have lpos : s.z l+1 = p := by omega
  have rpos : s.z r = p+1 := by omega
  rcases s.z_sep l r (by rintro rfl; omega) with h|h <;> omega

theorem rounded [Fintype C] (blocks : Fintype.card B = N) (retained : 2*N - s.R.card ≤ E)
    (height : H = 4*N+D) (p : B → ℕ) (V : Finset ℕ) (vacant : V.card ≤ D)
    (top : ∀ i, p i+2 ≤ H)
    (sep : ∀ i j, i ≠ j → Spacing.Separate (p i) 2 (p j) 2)
    (clear : ∀ i c, s.w c < p i ∨ p i+2 ≤ s.w c)
    (cover : ∀ x < H, x ∉ V → x ∈ univ.image s.w ∨ ∃ i, p i ≤ x ∧ x < p i+2) :
    ∃ R : Finset B, N - R.card ≤ 12*E + 5*D + 2 ∧
      ∀ i ∈ R, 0 < p i ∧ p i-1 ∈ univ.image s.w ∧ p i+2 ∈ univ.image s.w := by
  let cells (i : B) := Ico (s.x i) (s.x i+4)
  let M := range H \ s.good.biUnion cells
  have sub : s.good.biUnion cells ⊆ range H := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (s.x_top i))
  have dis : (↑s.good : Set B).PairwiseDisjoint cells := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro x hi hj
    have := mem_Ico.mp hi
    have := mem_Ico.mp hj
    rcases s.x_sep i j ne with h|h <;> omega
  have few : M.card ≤ 4*E + D := by
    have := s.plenty blocks retained
    unfold M
    rw [card_sdiff_of_subset sub, card_range, card_biUnion dis]
    simp only [cells, Nat.card_Ico, Nat.add_sub_cancel_left, sum_const, smul_eq_mul]
    omega
  have marked (i j) (touch : p i+2 = p j) : ∃ t ∈ M, p i ≤ t ∧ t < p i+4 := by
    by_contra! h
    have cov (t) (lo : p i ≤ t) (hi : t < p i+4) :
        ∃ k ∈ s.good, t ∈ Ico (s.x k) (s.x k+4) := by
      have inside : t ∈ range H := mem_range.mpr (by have := top j; omega)
      refine mem_biUnion.mp (show t ∈ s.good.biUnion cells from ?_)
      by_contra miss
      exact hi.not_ge (h t (mem_sdiff.mpr ⟨inside,miss⟩) lo)
    obtain ⟨l,hl,left⟩ := cov (p i) le_rfl (by omega)
    obtain ⟨r,hr,right⟩ := cov (p i+3) (by omega) (by omega)
    exact s.clash (p i) (fun c _ => by have := clear i c; have := clear j c; omega)
      hl hr (fun t h₁ h₂ => by obtain ⟨k,_,hk⟩ := cov t h₁ h₂; exact ⟨k,hk⟩) left right
  obtain ⟨R,size,ok⟩ := count p _ M V top sep cover marked
  exact ⟨R,by omega,ok⟩

end Survey
end DSA.Hardness.Grid.WallGeometry
