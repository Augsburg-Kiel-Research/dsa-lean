/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Insertion of central rows

A gap (p,w) comprises the w addresses starting at p. Keep gaps of
length zero so that each insertion adds exactly one gap. Two distinct
gaps are separated by an occupied address.
-/

namespace DSA.Join.Gaps
open Finset

abbrev Gap := ℕ × ℕ
abbrev State := Finset Gap

def Separate (S : State) : Prop :=
  ∀ g ∈ S, ∀ h ∈ S, g ≠ h → g.1 + g.2 < h.1 ∨ h.1 + h.2 < g.1

def Subgap (u g : Gap) : Prop := g.1 ≤ u.1 ∧ u.1 + u.2 ≤ g.1 + g.2

def left (g : Gap) (d : ℕ) : Gap := (g.1,d)
def right (g : Gap) (d : ℕ) : Gap := (g.1+d+1,g.2-1-d)

def split (S : State) (g : Gap) (d : ℕ) :=
  insert (left g d) (insert (right g d) (S.erase g))

variable {S : State} {g u : Gap} {d : ℕ}

theorem left_sub (h : d < g.2) : Subgap (left g d) g := by
  unfold Subgap left
  simp only
  omega

theorem right_sub (h : d < g.2) : Subgap (right g d) g := by
  unfold Subgap right
  simp only
  omega

theorem separated {h : Gap} (hs : Separate S) (hg : g ∈ S) (hu : Subgap u g)
    (hh : h ∈ S.erase g) : u.1 + u.2 < h.1 ∨ h.1 + h.2 < u.1 := by
  obtain ⟨hne,hh⟩ := mem_erase.mp hh
  have he := hs g hg h hh hne.symm
  unfold Subgap at hu
  omega

theorem absent (hs : Separate S) (hg : g ∈ S) (hu : Subgap u g) : u ∉ S.erase g := by
  intro hi
  have := separated hs hg hu hi
  omega

theorem separate_split (hs : Separate S) (hg : g ∈ S) (hd : d < g.2) :
    Separate (split S g d) := by
  intro x hx y hy hn
  have hl {w} (hw : w ∈ S.erase g) := separated hs hg (left_sub hd) hw
  have hr {w} (hw : w ∈ S.erase g) := separated hs hg (right_sub hd) hw
  have hb : (left g d).1 + (left g d).2 < (right g d).1 := Nat.lt_succ_self _
  simp only [split,mem_insert] at hx hy
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · contradiction
  · exact Or.inl hb
  · exact hl hy
  · exact Or.inr hb
  · contradiction
  · exact hr hy
  · exact (hl hx).symm
  · exact (hr hx).symm
  · exact hs _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy) hn

theorem left_ne (g : Gap) (d : ℕ) : left g d ≠ right g d := by
  intro h
  have h' : g.1 = g.1+d+1 := congrArg Prod.fst h
  omega

theorem sum_split (hs : Separate S) (hg : g ∈ S) (hd : d < g.2) (f : Gap → ℕ) :
    ∑ i ∈ split S g d, f i = f (left g d) + (f (right g d) + ∑ i ∈ S.erase g, f i) := by
  rw [split,sum_insert (by simp only [mem_insert,left_ne,absent hs hg (left_sub hd),or_self,not_false_eq_true]),
    sum_insert (absent hs hg (right_sub hd))]

theorem card_split (hs : Separate S) (hg : g ∈ S) (hd : d < g.2) :
    (split S g d).card = S.card+1 := by
  have he := sum_split hs hg hd (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at he
  have ha := card_erase_add_one hg
  omega

def total (S : State) := ∑ i ∈ S, i.2
def capacity (S : State) (r : ℕ) := ∑ i ∈ S, i.2 / r
def crooked (S : State) (r : ℕ) := S.filter fun i => ¬ r ∣ i.2

theorem total_split (hs : Separate S) (hg : g ∈ S) (hd : d < g.2) :
    total (split S g d) + 1 = total S := by
  unfold total
  rw [sum_split hs hg hd,← add_sum_erase _ _ hg]
  simp only [left,right]
  omega

theorem capacity_split {r : ℕ} (hr : 0 < r)
    (hs : Separate S) (hg : g ∈ S) (hd : d < g.2) :
    capacity (split S g d) r + (if r ∣ g.2 then 1 else 0) ≤ capacity S r := by
  have h : d / r + (g.2-1-d) / r ≤ (g.2-1) / r := by
    apply (Nat.le_div_iff_mul_le hr).mpr
    rw [add_mul]
    have h₁ := Nat.div_mul_le_self d r
    have h₂ := Nat.div_mul_le_self (g.2-1-d) r
    omega
  have h' : (g.2-1) / r + (if r ∣ g.2 then 1 else 0) ≤ g.2 / r := by
    split
    · rename_i he
      have hn : (g.2-1) < g.2 / r * r := by rw [Nat.div_mul_cancel he]; omega
      exact (Nat.div_lt_iff_lt_mul hr).mpr hn
    · exact Nat.div_le_div_right (by omega)
  unfold capacity
  rw [sum_split hs hg hd,← add_sum_erase _ (fun i => i.2 / r) hg]
  simp only [left,right]
  omega

theorem remainder (S : State) (r : ℕ) : (crooked S r).card + capacity S r * r ≤ total S := by
  unfold crooked capacity total
  have he : (S.filter fun i => ¬ r ∣ i.2).card = ∑ i ∈ S, if ¬ r ∣ i.2 then 1 else 0 := by
    rw [← sum_filter]; simp
  rw [he, sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have := Nat.mod_add_div i.2 r
  rw [mul_comm (i.2 / r)]
  split
  · rename_i hn
    have := mt Nat.dvd_of_mod_eq_zero hn
    omega
  · omega

end DSA.Join.Gaps
