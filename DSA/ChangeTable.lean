/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ChangeRuns

@[expose] public section

/-!
# Full blocks of sixteen times the number of columns

Ranks begin at zero. Positive ranks always have a specified slot.
The full blocks partition ranks starting with rank one.
-/
namespace DSA.Batch.Change
open Finset
open scoped Classical
noncomputable section

structure Table (s : ℕ) where
  pos : 0 < s
  times : Finset ℚ
  pure : Fin s → Finset ℚ
  sub : ∀ i, pure i ⊆ times
  color : Fin s → ℚ → Bool
  runs : ∀ i, Runs (pure i) (color i)

def len (s : ℕ) := 16*s
abbrev Block (s : ℕ) := Fin s × ℕ

namespace Table
variable {s : ℕ} (T : Table s)

def rank (i : Fin s) (t : ℚ) := (T.runs i).rank t
def top (i : Fin s) := (T.runs i).top

def span (i : Fin s) (a b : ℕ) :=
  T.times.filter fun t => a ≤ T.rank i t ∧ T.rank i t ≤ b

theorem interval (i : Fin s) (a b : ℕ) : Interval T.times (T.span i a b) := by
  refine ⟨filter_subset _ _,?_⟩
  intro x hx z hz y hy hxy hyz
  exact mem_filter.mpr ⟨hy,(mem_filter.mp hx).2.1.trans ((T.runs i).mono hxy),
    ((T.runs i).mono hyz).trans (mem_filter.mp hz).2.2⟩

theorem span_sub (i : Fin s) {a b c d : ℕ} (hl : a ≤ b) (hu : c ≤ d) :
    T.span i b c ⊆ T.span i a d := by
  intro t ht
  obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,hl.trans h₁,h₂.trans hu⟩

def blocks := (univ : Finset (Fin s)).biUnion fun i =>
  (range (T.top i / len s)).image (fun n => (i,n))

theorem mem_blocks (j : Block s) : j ∈ T.blocks ↔ (j.2+1)*len s ≤ T.top j.1 := by
  have hp : 0 < len s := Nat.mul_pos (by decide) T.pos
  rcases j with ⟨i,n⟩
  rw [← Nat.le_div_iff_mul_le hp]
  simp [blocks,Nat.succ_le_iff]

def first (j : Block s) (k : ℕ) := j.2 * len s + 2*k + 1
def selected (j : Block s) (p : Pick) :=
  if paint (first j p.1) = p.2 then first j p.1 else first j p.1 + 1

theorem selected_bit (j : Block s) (p : Pick) : paint (selected j p) = p.2 := by
  unfold selected
  split
  · assumption
  rename_i h
  rw [paint_succ]
  cases h₁ : paint (first j p.1) <;> cases h₂ : p.2 <;> simp_all only [Bool.not_false,
    Bool.not_true,not_true_eq_false]

theorem selected_bounds (j : Block s) (p : Pick) :
    first j p.1 ≤ selected j p ∧ selected j p ≤ first j p.1 + 1 := by
  unfold selected
  split <;> omega

theorem full_bounds (j : Block s) (k : ℕ) (hk : k ∈ range (8*s)) :
    j.2*len s + 1 ≤ first j k ∧ first j k + 1 ≤ (j.2+1)*len s := by
  have := mem_range.mp hk
  unfold first
  rw [Nat.succ_mul j.2]
  unfold len
  omega

def schedule : Blocks (Block s) (Fin s) where
  times := T.times
  word t i := paint (T.rank i t)
  col := Prod.fst
  full j := T.span j.1 (j.2*len s+1) ((j.2+1)*len s)
  pair j k := T.span j.1 (first j k) (first j k+1)
  run j p := T.span j.1 (selected j p) (selected j p)
  K := range (8*s)
  many := by rw [Fintype.card_fin,card_range]; have := T.pos; omega

theorem valid : T.schedule.Valid T.blocks := by
  constructor
  · exact fun _ _ => T.interval _ _ _
  · intro j hj l hl he t ht ht'
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ht
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp ht'
    change j.1 = l.1 at he
    rw [he] at h₁ h₂
    apply Prod.ext he
    rcases lt_trichotomy j.2 l.2 with h | h | h
    · have := Nat.mul_le_mul_right (len s) (show j.2+1 ≤ l.2 from h)
      omega
    · exact h
    · have := Nat.mul_le_mul_right (len s) (show l.2+1 ≤ j.2 from h)
      omega
  · intro j _ k hk
    obtain ⟨hl,hu⟩ := full_bounds j k hk
    exact ⟨T.interval _ _ _,T.span_sub _ hl hu⟩
  · intro j _ k _ l _ t ht ht'
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ht
    obtain ⟨_,h₃,h₄⟩ := mem_filter.mp ht'
    unfold first at *
    omega
  · intro j _ p _
    obtain ⟨hl,hu⟩ := selected_bounds j p
    refine ⟨T.interval _ _ _,T.span_sub _ hl hu,?_⟩
    intro t ht
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ht
    change paint (T.rank j.1 t) = _
    rw [le_antisymm h₂ h₁,selected_bit]
  · intro j hj k hk
    obtain ⟨hl,hu⟩ := full_bounds j k hk
    have hh := hu.trans ((T.mem_blocks j).mp hj)
    obtain ⟨t,ht,he⟩ := (T.runs j.1).hit (first j k) (by omega) (by exact Nat.le_of_succ_le hh)
    exact ⟨t,mem_filter.mpr ⟨T.sub _ ht,he.ge,he.le.trans (Nat.le_succ _)⟩⟩

end Table
end
end DSA.Batch.Change
