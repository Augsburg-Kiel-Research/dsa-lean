/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinWords

@[expose] public section

/-!
# Gaps between occupied addresses

The open gaps cover every unoccupied address. Their right boundaries
are occupied or at the end of the strip. Consequently each filler
lies entirely in one gap, even if a filler crosses several unit rows.
-/

namespace DSA.Join.Gaps
open Finset

def Contains (g : Gap) (q : ℕ) := g.1 ≤ q ∧ q < g.1 + g.2

structure Vacant (S : State) (H i : ℕ) (P : ℕ → Prop) : Prop where
  sep : Separate S
  card : S.card ≤ i+1
  room : total S + i ≤ H
  cover : ∀ q, q < H → ¬ P q → ∃ g ∈ S, Contains g q
  boundary : ∀ g ∈ S, H ≤ g.1 + g.2 ∨ P (g.1+g.2)

def Fill (H r m : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ x : Fin m → ℕ, (∀ i, x i + r ≤ H) ∧
    (∀ i j, i ≠ j → x i + r ≤ x j ∨ x j + r ≤ x i) ∧
    ∀ i q, x i ≤ q → q < x i+r → ¬ P q

variable {S : State} {g : Gap} {P Q : ℕ → Prop} {H i d r m : ℕ}

theorem start_vacant (H : ℕ) {P : ℕ → Prop} :
    Vacant (start H) H 0 P := by
  refine ⟨start_separate H,by simp [start],by simp [total,start],?_,?_⟩
  · intro q hq _
    exact ⟨(0,H),mem_singleton_self _,by simp [Contains,hq]⟩
  · simp [start]

theorem Vacant.next (h : Vacant S H i P) (hg : g ∈ S) (hd : d < g.2)
    (he : ∀ q, Q q ↔ P q ∨ q = g.1+d) :
    Vacant (split S g d) H (i+1) Q := by
  have hc := h.card
  have hw := h.room
  refine ⟨separate_split h.sep hg hd,?_,?_,?_,?_⟩
  · rw [card_split h.sep hg hd]; omega
  · have := total_split h.sep hg hd
    omega
  · intro q hq hn
    rw [he,not_or] at hn
    obtain ⟨u,hu,hh⟩ := h.cover q hq hn.1
    by_cases hne : u = g
    · subst u
      unfold Contains at hh
      rcases lt_or_gt_of_ne hn.2 with hl|hr
      · exact ⟨left g d,mem_insert_self ..,hh.1,hl⟩
      · refine ⟨right g d,mem_insert_of_mem (mem_insert_self ..),?_⟩
        simp only [Contains,right]
        omega
    · exact ⟨u,mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne,hu⟩)),hh⟩
  · intro u hu
    rw [he]
    simp only [split,mem_insert] at hu
    rcases hu with rfl|rfl|hu
    · exact Or.inr (Or.inr rfl)
    · rw [show (right g d).1 + (right g d).2 = g.1 + g.2 by
        simp only [right]; omega]
      exact (h.boundary _ hg).imp_right Or.inl
    · exact (h.boundary _ (mem_of_mem_erase hu)).imp_right Or.inl

theorem Vacant.fit (h : Vacant S H i P) (hr : 0 < r) (hf : Fill H r m P) :
    m ≤ capacity S r := by
  classical
  obtain ⟨x,xt,xd,xp⟩ := hf
  have inside (j : Fin m) : ∃ g ∈ S, g.1 ≤ x j ∧ x j + r ≤ g.1+g.2 := by
    obtain ⟨g,hg,hl,hu⟩ := h.cover (x j) ((Nat.lt_add_of_pos_right hr).trans_le (xt j))
      (xp j _ le_rfl (Nat.lt_add_of_pos_right hr))
    refine ⟨g,hg,hl,?_⟩
    rcases h.boundary _ hg with ha|ha
    · exact (xt j).trans ha
    · exact le_of_not_gt fun hh => xp j _ hu.le hh ha
  choose u hu hl ht using inside
  have units (g : Gap) : ∑ _j ∈ univ.filter (fun j => u j = g), (1:ℕ) ≤ g.2/r := by
    let B := univ.filter (fun j => u j = g)
    let f := fun j => (x j-g.1)/r
    have hh (j : Fin m) (hj : j ∈ B) : g.1 ≤ x j ∧ x j + r ≤ g.1+g.2 := by
      rw [← (mem_filter.mp hj).2]
      exact ⟨hl j,ht j⟩
    have hb (j : Fin m) (hj : j ∈ B) : f j ∈ range (g.2/r) := by
      have hh' := hh j hj
      apply mem_range.mpr
      change f j + 1 ≤ _
      rw [Nat.le_div_iff_mul_le hr,add_mul,one_mul]
      exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans (by omega)
    have steps (j k : Fin m) (hj : j ∈ B) (hk : k ∈ B) (hd : x j+r ≤ x k) :
        f j < f k := by
      have hj' := hh j hj
      have hk' := hh k hk
      change f j+1 ≤ (x k-g.1)/r
      rw [Nat.le_div_iff_mul_le hr,add_mul,one_mul]
      exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans (by omega)
    have hinj : Set.InjOn f B := by
      intro j hj k hk he
      by_contra hn
      rcases xd j k hn with h₁|h₂
      · exact (steps j k hj hk h₁).ne he
      · exact (steps k j hk hj h₂).ne he.symm
    simpa [B] using card_le_card_of_injOn f hb hinj
  have hsum := sum_le_sum (s := S) (fun g _ => units g)
  rw [sum_fiberwise_of_maps_to (g := u) (fun j _ => hu j)] at hsum
  simpa [capacity] using hsum

end DSA.Join.Gaps
