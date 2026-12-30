/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityBand

@[expose] public section

namespace DSA.Hardness.Arity
open Finset

variable {ι : Type} [Fintype ι] {H : ℕ} (B : Grid.Band ι H)

def oriented (c : Bool) (R S : Finset ℕ) :=
  if c then score R S else score S R

/-- Count absolute red runs, with the active color written first. -/
def points (c : Bool) (R S : Finset ℕ) :=
  if c then totalScore B R S else totalScore B S R

variable {B} {R S X Y : Finset ℕ} {c : Bool} {l u x d : ℕ}

theorem points_eq (B : Grid.Band ι H) (c : Bool) (R S : Finset ℕ) :
    points B c R S = ∑ i, oriented c (Ico (B.c i).lo (B.c i).hi ∩ R)
        (Ico (B.c i).lo (B.c i).hi ∩ S) := by
  cases c <;> simp only [points,oriented,Bool.false_eq_true,↓reduceIte,totalScore_eq]

theorem points_mono (h : R ⊆ X) (k : S ⊆ Y) :
    points B c R S ≤ points B c X Y := by
  rw [points_eq,points_eq]
  refine sum_le_sum fun i _ => ?_
  have h₁ := inter_subset_inter (Subset.rfl : Ico (B.c i).lo (B.c i).hi ⊆ _) h
  have h₂ := inter_subset_inter (Subset.rfl : Ico (B.c i).lo (B.c i).hi ⊆ _) k
  cases c
  · exact score_mono h₂ h₁
  · exact score_mono h₁ h₂

private theorem hit_unique (B : Grid.Band ι H) (x : ℕ) :
    (∑ i, if x ∈ Ico (B.c i).lo (B.c i).hi then 1 else 0) ≤ 1 := by
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
  refine card_le_one.mpr ?_
  intro i hi j hj
  have := mem_Ico.mp (mem_filter.mp hi).2
  have := mem_Ico.mp (mem_filter.mp hj).2
  by_contra ne
  have := B.dis i j ne
  omega

private theorem i_insert (s R : Finset ℕ) {x : ℕ} (h : x ∈ s) :
    s ∩ insert x R = insert x (s ∩ R) := by
  ext a
  by_cases e : a = x <;> simp [e,h]

private theorem i_skip (s R : Finset ℕ) {x : ℕ} (h : x ∉ s) :
    s ∩ insert x R = s ∩ R := by
  ext a
  by_cases e : a = x <;> simp [e,h]

theorem points_insert (x : ℕ) :
    points B c (insert x R) S ≤ points B c R S + 1 := by
  refine le_trans ?_ (Nat.add_le_add_left (hit_unique B x) _)
  rw [points_eq,points_eq,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · next h =>
      rw [i_insert _ _ h]
      cases c <;> simp only [oriented,Bool.false_eq_true,↓reduceIte]
      · exact score_blue_insert _ _ _
      · exact score_red_insert _ _ _
  · next h => rw [i_skip _ _ h, Nat.add_zero]

theorem discard (A : Finset ℕ) :
    points B c (R ∪ A) S ≤ points B c R S + A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x s hn ih =>
    rw [union_insert,card_insert_of_notMem hn,← Nat.add_assoc]
    exact (points_insert x).trans (Nat.add_le_add_right ih _)

def Within (B : Grid.Band ι H) (l u : ℕ) :=
  ∃ i, (B.c i).lo ≤ l ∧ u ≤ (B.c i).hi

structure Gain (c : Bool) (d l u x : ℕ) (X Y : Finset ℕ) : Prop where
  start : x ∈ Ico l u
  left : X ⊆ Ico l u
  right : Y ⊆ Ico l u
  gain : ∀ R S, Quiet l u R → Quiet l u S →
    oriented c (insert x R) S + d ≤ oriented c (R ∪ X) (S ∪ Y)

theorem Gain.lift (g : Gain c d l u x X Y) (w : Within B l u)
    (h : Quiet l u R) (k : Quiet l u S) :
    points B c (insert x R) S + d ≤ points B c (R ∪ X) (S ∪ Y) := by
  classical
  obtain ⟨i,hl,hu⟩ := w
  rw [points_eq,points_eq,
    show d = ∑ j : ι, if j = i then d else 0 by simp,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hx := mem_Ico.mp g.start
  split
  · next e =>
      subst j
      have sub : Ico l u ⊆ Ico (B.c i).lo (B.c i).hi := by
        intro a ha
        have := mem_Ico.mp ha
        exact mem_Ico.mpr (by omega)
      rw [i_insert _ _ (sub g.start), inter_union_distrib_left, inter_union_distrib_left,
        inter_eq_right.mpr (g.left.trans sub),inter_eq_right.mpr (g.right.trans sub)]
      exact g.gain _ _ (fun t ht => h t (mem_inter.mp ht).2)
        (fun t ht => k t (mem_inter.mp ht).2)
  · next ne =>
      have miss : x ∉ Ico (B.c j).lo (B.c j).hi := by
        intro m
        have := mem_Ico.mp m
        have := B.dis j i ne
        omega
      rw [i_skip _ _ miss,Nat.add_zero]
      have r : Ico (B.c j).lo (B.c j).hi ∩ R ⊆ Ico (B.c j).lo (B.c j).hi ∩ (R ∪ X) :=
        inter_subset_inter Subset.rfl subset_union_left
      have s : Ico (B.c j).lo (B.c j).hi ∩ S ⊆ Ico (B.c j).lo (B.c j).hi ∩ (S ∪ Y) :=
        inter_subset_inter Subset.rfl subset_union_left
      cases c
      · exact score_mono s r
      · exact score_mono r s

theorem Gain.slide {p : ℕ} (c : Bool) (hx : x ∈ Ico l u) (hp : p ∈ Ico l u) :
    Gain c 0 l u x {p} ∅ := by
  refine ⟨hx,singleton_subset_iff.mpr hp,empty_subset _,?_⟩
  intro R S h k
  rw [union_singleton,union_empty,Nat.add_zero]
  cases c <;> simp only [oriented,Bool.false_eq_true,↓reduceIte]
  · have := mem_Ico.mp hp
    exact slide_blue R k hx hp (fun m => by have := h p m; omega)
  · exact (slide_red R k hx hp).le

theorem Gain.triple {p q t : ℕ} (c : Bool) (hx : x ∈ Ico l u)
    (hp : p ∈ Ico l u) (hq : q ∈ Ico l u) (ht : t ∈ Ico l u)
    (ord : (p < q ∧ q < t) ∨ (t < q ∧ q < p)) :
    Gain c 1 l u x {p,t} {q} := by
  refine ⟨hx,insert_subset hp (singleton_subset_iff.mpr ht),singleton_subset_iff.mpr hq,?_⟩
  intro R S h k
  rw [union_insert,union_singleton,union_singleton]
  rcases ord with ⟨a,b⟩|⟨a,b⟩
  · cases c <;> simp only [oriented,Bool.false_eq_true,↓reduceIte]
    · exact replace_blue k h hx hp ht a b
    · exact replace_red k hx hp ht a b R
  · rw [insert_comm]
    cases c <;> simp only [oriented,Bool.false_eq_true,↓reduceIte]
    · exact replace_blue k h hx ht hp a b
    · exact replace_red k hx ht hp a b R

end DSA.Hardness.Arity
