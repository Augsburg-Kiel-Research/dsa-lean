/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.Spacing
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Five snapshots of a ternary division

The interval is bounded by two fixed addresses. Positions are absolute,
and cell `x` stands for the address interval [x,x+1). For each batch we
record all the bottom addresses in this interval. A batch that lives
through several snapshots uses exactly the same addresses at each one.
Only the parent multiplicity is prescribed.
-/

namespace DSA.Hardness.Spacing.Division
open Finset

inductive Kind where
  | parent | ten | eleven | first | three | second | four | last
  deriving DecidableEq

open Kind

def size : Kind → ℕ
  | parent => 21
  | ten => 10
  | eleven => 11
  | first | second | last => 7
  | three => 3
  | four => 4

/-- All active batches at the start and after each of the four events. -/
def live : Fin 5 → Finset Kind
  | 0 => {parent}
  | 1 => {ten, eleven}
  | 2 => {eleven, first, three}
  | 3 => {first, three, second, four}
  | 4 => {first, second, last}

abbrev Positions := Kind → Finset ℕ

def cells (a : ℕ) (k : Kind) (x : ℕ) := Ico x (x + size k * a)

def busy (A : Positions) (a : ℕ) (j : Fin 5) :=
  (live j).biUnion fun k => (A k).biUnion (cells a k)

/-- The hypotheses concern the actual cells of the requests. In particular
there is no assumed order on the bottoms of any two batches. -/
structure Fits (A : Positions) (a lo hi : ℕ) : Prop where
  pos : 0 < a
  initial : (A parent).card = 1
  within : ∀ k, ∀ x ∈ A k, cells a k x ⊆ Ico lo hi
  disjoint : ∀ j, ∀ k ∈ live j, ∀ l ∈ live j, ∀ x ∈ A k, ∀ y ∈ A l,
    k ≠ l ∨ x ≠ y → Disjoint (cells a k x) (cells a l y)

variable {A : Positions} {a lo hi : ℕ}

/-- The interval is tested for unused space separately at each snapshot. -/
def Small (A : Positions) (a lo hi : ℕ) : Prop :=
  ∀ j, (Ico lo hi \ busy A a j).card < a

private theorem positive (ha : 0 < a) (k : Kind) : 0 < size k * a :=
  Nat.mul_pos (by cases k <;> decide) ha

namespace Fits

theorem bounds (h : Fits A a lo hi) {k : Kind} {x : ℕ} (hx : x ∈ A k) :
    lo ≤ x ∧ x + size k * a ≤ hi := by
  have hp := positive h.pos k
  have bot := mem_Ico.mp (h.within k x hx (mem_Ico.mpr
    (show x ≤ x ∧ x < x + size k * a by omega)))
  have top := mem_Ico.mp (h.within k x hx (mem_Ico.mpr
    (show x ≤ x + size k * a - 1 ∧ x + size k * a - 1 < x + size k * a by omega)))
  omega

theorem separate (h : Fits A a lo hi) (j : Fin 5) {k l : Kind} {x y : ℕ}
    (hx : x ∈ A k) (hy : y ∈ A l) (hk : k ∈ live j) (hl : l ∈ live j) (hne : k ≠ l) :
    Separate x (size k * a) y (size l * a) := by
  have hp := positive h.pos k
  have hq := positive h.pos l
  have hd := disjoint_left.mp (h.disjoint j k hk l hl x hx y hy (.inl hne))
  unfold Separate
  by_contra e
  exact hd (a := max x y) (mem_Ico.mpr (by omega)) (mem_Ico.mpr (by omega))

theorem inside (h : Fits A a lo hi) (j : Fin 5) : busy A a j ⊆ Ico lo hi :=
  biUnion_subset.mpr fun k _ => biUnion_subset.mpr fun x hx => h.within k x hx

/-- The area at a snapshot is derived by adding the sizes of all disjoint
families, accounting also for disjointness within each family. -/
theorem occupied (h : Fits A a lo hi) (j : Fin 5) :
    (busy A a j).card = (∑ k ∈ live j, size k * (A k).card) * a := by
  have outer : (↑(live j) : Set Kind).PairwiseDisjoint
      (fun k => (A k).biUnion (cells a k)) := by
    intro k hk l hl ne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,hxz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,hyz⟩ := mem_biUnion.mp hz'
    exact disjoint_left.mp (h.disjoint j k hk l hl x hx y hy (.inl ne)) hxz hyz
  rw [busy, card_biUnion outer, sum_mul]
  refine sum_congr rfl ?_
  intro k hk
  have inner : (↑(A k) : Set ℕ).PairwiseDisjoint (cells a k) :=
    fun x hx y hy ne => h.disjoint j k hk k hk x hx y hy (.inr ne)
  rw [card_biUnion inner]
  simp [cells, Nat.card_Ico, mul_left_comm, mul_assoc]

theorem snapshot (h : Fits A a lo hi) (hs : Small A a lo hi) (j : Fin 5) :
    let n := ∑ k ∈ live j, size k * (A k).card
    n*a ≤ hi-lo ∧ hi-lo < n*a+a := by
  have eq := card_sdiff_of_subset (h.inside j)
  have le := card_le_card (h.inside j)
  have hu := hs j
  rw [Nat.card_Ico, h.occupied j] at eq le
  dsimp only
  omega

theorem width (h : Fits A a lo hi) (hs : Small A a lo hi) :
    ∃ σ, σ < a ∧ hi = lo + 21*a + σ := by
  have e := h.snapshot hs 0
  simp [live, size, h.initial] at e
  have := h.pos
  exact ⟨hi - (lo + 21*a), by omega, by omega⟩

/-- There is exactly one request of each of the seven arriving kinds.
The five small-slack hypotheses allow arbitrary multiplicities a priori. -/
theorem counts (h : Fits A a lo hi) (hs : Small A a lo hi) :
    ∀ k, (A k).card = 1 := by
  obtain ⟨σ, hσ, e⟩ := h.width hs
  have hw : hi-lo = 21*a+σ := by omega
  have bound (j : Fin 5) := h.snapshot hs j
  obtain ⟨l₁,l₂,l₃,l₄,l₅,l₆,l₇⟩ :=
    division_counts (n₁₀ := (A ten).card) (n₁₁ := (A eleven).card)
      (n₇ := (A first).card) (n₃ := (A three).card) (n₇' := (A second).card)
      (n₄ := (A four).card) (n₇'' := (A last).card) hσ (by
        intro n hn
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl
        · simpa [live, size, hw, add_assoc] using bound 1
        · simpa [live, size, hw, add_assoc] using bound 2
        · simpa [live, size, hw, add_assoc] using bound 3
        · simpa [live, size, hw, add_assoc] using bound 4)
  intro k
  cases k <;> first | exact h.initial | assumption

end Fits

/-- The order of the four post-event snapshots, including both temporary
requests. The two persistent children are outside the last child. -/
def Forward (a x y r t s f b : ℕ) : Prop :=
  x + 10*a ≤ y ∧
  r + 7*a ≤ t ∧ t + 3*a ≤ y ∧
  t + 3*a ≤ f ∧ f + 4*a ≤ s ∧
  r + 7*a ≤ b ∧ b + 7*a ≤ s

def Backward (a x y r t s f b : ℕ) : Prop :=
  y + 11*a ≤ x ∧
  y + 11*a ≤ t ∧ t + 3*a ≤ r ∧
  s + 7*a ≤ f ∧ f + 4*a ≤ t ∧
  s + 7*a ≤ b ∧ b + 7*a ≤ r

private theorem translated {x y u v : ℕ} (hx : lo ≤ x) (hy : lo ≤ y)
    (h : Separate x u y v) : Separate (x-lo) u (y-lo) v := by
  unfold Separate at *
  omega

/-- Apply the local order argument in coordinates relative to the bottom
boundary, then put the temporary requests back into the order. -/
private theorem geometry {σ x y r t s f b : ℕ} (hσ : σ < a) (e : hi = lo + 21*a + σ)
    (hx : lo ≤ x ∧ x + 10*a ≤ hi) (hy : lo ≤ y ∧ y + 11*a ≤ hi)
    (hr : lo ≤ r ∧ r + 7*a ≤ hi) (ht : lo ≤ t ∧ t + 3*a ≤ hi)
    (hs : lo ≤ s ∧ s + 7*a ≤ hi) (hf : lo ≤ f ∧ f + 4*a ≤ hi)
    (hb : lo ≤ b ∧ b + 7*a ≤ hi)
    (hxy : Separate x (10*a) y (11*a))
    (hry : Separate r (7*a) y (11*a)) (hty : Separate t (3*a) y (11*a))
    (hrt : Separate r (7*a) t (3*a))
    (hrs : Separate r (7*a) s (7*a)) (hts : Separate t (3*a) s (7*a))
    (hrb : Separate r (7*a) b (7*a)) (hsb : Separate s (7*a) b (7*a))
    (hrf : Separate r (7*a) f (4*a))
    (htf : Separate t (3*a) f (4*a)) (hfs : Separate f (4*a) s (7*a)) :
    Forward a x y r t s f b ∨ Backward a x y r t s f b := by
  have key := division_order hσ (x := x-lo) (y := y-lo) (r := r-lo)
    (t := t-lo) (s := s-lo) (b := b-lo)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (translated hx.1 hy.1 hxy) (translated hr.1 hy.1 hry)
    (translated ht.1 hy.1 hty) (translated hr.1 ht.1 hrt)
    (translated hr.1 hs.1 hrs) (translated ht.1 hs.1 hts)
    (translated hr.1 hb.1 hrb) (translated hs.1 hb.1 hsb)
  clear hxy hry hrs hrb hsb hts
  rcases key with key | key
  · have orient : x + 10*a ≤ y ∧ r + 7*a ≤ b ∧ b + 7*a ≤ s := by omega
    clear key
    have r_before : r + 7*a ≤ t := hrt.resolve_right (by omega)
    have t_before : t + 3*a ≤ y := hty.resolve_right (by omega)
    have f_before : f + 4*a ≤ s := hfs.resolve_right (by omega)
    have rf : r + 7*a ≤ f := hrf.resolve_right (by omega)
    have tf : t + 3*a ≤ f := htf.resolve_right (by omega)
    exact Or.inl ⟨orient.1, r_before, t_before, tf, f_before, orient.2⟩
  · have orient : y + 11*a ≤ x ∧ s + 7*a ≤ b ∧ b + 7*a ≤ r := by omega
    clear key
    have r_after : t + 3*a ≤ r := hrt.resolve_left (by omega)
    have t_after : y + 11*a ≤ t := hty.resolve_left (by omega)
    have f_after : s + 7*a ≤ f := hfs.resolve_left (by omega)
    have fr : f + 4*a ≤ r := hrf.resolve_left (by omega)
    have ft : f + 4*a ≤ t := htf.resolve_left (by omega)
    exact Or.inr ⟨orient.1, t_after, r_after, f_after, ft, orient.2⟩

/-- All arrivals are unique and have the indicated order or its reflection.
The only assumptions are the packing of the five snapshots in a common
bounded interval and fewer than `a` unused cells at each snapshot. -/
theorem ordered (h : Fits A a lo hi) (hs : Small A a lo hi) :
    ∃ p x y r t s f b : ℕ, A parent = {p} ∧ A ten = {x} ∧ A eleven = {y} ∧
      A first = {r} ∧ A three = {t} ∧ A second = {s} ∧ A four = {f} ∧ A last = {b} ∧
      (Forward a x y r t s f b ∨ Backward a x y r t s f b) := by
  obtain ⟨σ, hσ, e⟩ := h.width hs
  have one (k) := card_eq_one.mp (h.counts hs k)
  obtain ⟨p,hp⟩ := one parent
  obtain ⟨x,hx⟩ := one ten
  obtain ⟨y,hy⟩ := one eleven
  obtain ⟨r,hr⟩ := one first
  obtain ⟨t,ht⟩ := one three
  obtain ⟨s,hS⟩ := one second
  obtain ⟨f,hf⟩ := one four
  obtain ⟨b,hb⟩ := one last
  refine ⟨p,x,y,r,t,s,f,b,hp,hx,hy,hr,ht,hS,hf,hb,?_⟩
  have mem {k : Kind} {u : ℕ} (eq : A k = {u}) : u ∈ A k := by simp [eq]
  exact geometry hσ e
    (h.bounds (mem hx)) (h.bounds (mem hy)) (h.bounds (mem hr))
    (h.bounds (mem ht)) (h.bounds (mem hS)) (h.bounds (mem hf)) (h.bounds (mem hb))
    (h.separate 1 (mem hx) (mem hy) (by decide) (by decide) (by decide))
    (h.separate 2 (mem hr) (mem hy) (by decide) (by decide) (by decide))
    (h.separate 2 (mem ht) (mem hy) (by decide) (by decide) (by decide))
    (h.separate 2 (mem hr) (mem ht) (by decide) (by decide) (by decide))
    (h.separate 3 (mem hr) (mem hS) (by decide) (by decide) (by decide))
    (h.separate 3 (mem ht) (mem hS) (by decide) (by decide) (by decide))
    (h.separate 4 (mem hr) (mem hb) (by decide) (by decide) (by decide))
    (h.separate 4 (mem hS) (mem hb) (by decide) (by decide) (by decide))
    (h.separate 3 (mem hr) (mem hf) (by decide) (by decide) (by decide))
    (h.separate 3 (mem ht) (mem hf) (by decide) (by decide) (by decide))
    (h.separate 3 (mem hf) (mem hS) (by decide) (by decide) (by decide))

/-- Offsets in units of `a` for the placement with no unused space. -/
def offset : Kind → ℕ
  | parent | ten | first => 0
  | eleven | four => 10
  | three | last => 7
  | second => 14

def intended (lo a : ℕ) : Positions := fun k => {lo + offset k * a}

private theorem table :
    ∀ j : Fin 5, ∀ k ∈ live j, ∀ l ∈ live j, k ≠ l →
      offset k + size k ≤ offset l ∨ offset l + size l ≤ offset k := by decide

theorem intended_fits (lo : ℕ) (ha : 0 < a) :
    Fits (intended lo a) a lo (lo + 21*a) := by
  refine ⟨ha, card_singleton _, ?_, ?_⟩
  · intro k x hx z hz
    obtain rfl := mem_singleton.mp hx
    have hu : offset k + size k ≤ 21 := by cases k <;> decide
    have bound := Nat.mul_le_mul_right a hu
    rw [add_mul] at bound
    have hz' := mem_Ico.mp hz
    exact mem_Ico.mpr (by omega)
  · intro j k hk l hl x hx y hy ne
    obtain rfl := mem_singleton.mp hx
    obtain rfl := mem_singleton.mp hy
    have neq : k ≠ l := by
      intro e
      subst l
      exact ne.elim (fun h => h rfl) (fun h => h rfl)
    refine disjoint_left.mpr ?_
    intro z h₁ h₂
    have h₃ := mem_Ico.mp h₁
    have h₄ := mem_Ico.mp h₂
    rcases table j k hk l hl neq with h | h <;>
      have he := Nat.mul_le_mul_right a h <;> rw [add_mul] at he <;> omega

/-- All five slots fill the entire parent interval, not only the last slot. -/
theorem intended_full (lo : ℕ) (ha : 0 < a) (j : Fin 5) :
    busy (intended lo a) a j = Ico lo (lo + 21*a) := by
  have fit := intended_fits lo ha
  refine eq_of_subset_of_card_le (fit.inside j) ?_
  rw [fit.occupied j, Nat.card_Ico]
  fin_cases j <;> simp [live, intended, size]

theorem intended_small (lo : ℕ) (ha : 0 < a) :
    Small (intended lo a) a lo (lo + 21*a) := by
  intro j
  rw [intended_full lo ha, sdiff_self]
  change (∅ : Finset ℕ).card < a
  rw [card_empty]
  exact ha

end DSA.Hardness.Spacing.Division
