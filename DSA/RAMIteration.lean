/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRules
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace DSA.RAM.Block
open Finset
variable {k : ℕ} {I : Input}

/-- A proof rule for a finite scan. Each step may have its own bit
bound. Tests are charged even for the final unsuccessful iteration. -/
theorem iterate {t : Test k} {a : Block k} {N c : ℕ}
    (R : ℕ → Frame k → Prop) (cost : ℕ → ℕ)
    (test : ∀ i ≤ N, ∀ x, R i x → (t.eval x = true ↔ i < N) ∧ t.cost x ≤ c)
    (body : ∀ i < N, ∀ x, R i x → ∃ y, Exec I a x y (cost i) ∧ R (i+1) y)
    {x : Frame k} (h : R 0 x) :
    ∃ y, Exec I (.loop t a) x y ((N+1)*(c+1) + ∑ i ∈ range N, cost i) ∧ R N y := by
  suffices hh : ∀ i ≤ N, ∀ s, R i s → ∃ y m, Exec I (.loop t a) s y m ∧ R N y ∧
      m + i*(c+1) + (∑ j ∈ range i, cost j) ≤ (N+1)*(c+1) + ∑ j ∈ range N, cost j by
    obtain ⟨y,m,hr,hy,hm⟩ := hh 0 (Nat.zero_le _) x h
    exact ⟨y,hr.weaken (by simpa using hm),hy⟩
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro s hs
    obtain ⟨he,hc⟩ := test N le_rfl s hs
    refine ⟨s,_,.done (by simpa using he : t.eval s = false),hs,?_⟩
    rw [Nat.add_mul,one_mul]
    omega
  | of_succ i hi ih =>
    intro s hs
    obtain ⟨he,hc⟩ := test i (Nat.le_of_succ_le hi) s hs
    obtain ⟨u,hu,hr⟩ := body i hi s hs
    obtain ⟨y,m,hy,hR,hm⟩ := ih u hr
    refine ⟨y,_,.more (he.mpr hi) hu hy,hR,?_⟩
    rw [sum_range_succ,Nat.add_mul,one_mul] at hm
    omega

theorem counter_test {N i : ℕ} {s : Frame k} {r l : Fin k} (hi : i ≤ N)
    (hr : s.reg r = i) (hl : s.reg l = N) :
    let t : Test k := ⟨.less,r,l⟩
    (t.eval s = true ↔ i < N) ∧ t.cost s ≤ 2*bits N + 1 := by
  simp only [Test.eval,compareInt,hr,hl,decide_eq_true_eq,Int.ofNat_lt,Test.cost]
  have h : bits i ≤ bits N := by
    simpa only [bits,Int.natAbs_natCast] using Nat.succ_le_succ (Nat.size_le_size hi)
  exact ⟨trivial,by omega⟩

end DSA.RAM.Block
