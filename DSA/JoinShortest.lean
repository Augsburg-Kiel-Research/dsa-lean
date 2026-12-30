/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinShortPower

@[expose] public section

/-!
# One queue of shortest pairs

For all n greater than 2¹²⁸, joining the unit pairs can produce
a gap whose cube exceeds n/2³⁷. The instance has peak n, and all
the designated lifetimes have length exactly one.
-/

namespace DSA.Join.Short

theorem shortest_pairs (n : ℕ) (hn : 2^128 < n) :
    let s := digits n
    ∃ (hs : 0 < s) (σ : Equiv.Perm (Fin n)),
      2^(s-1) < n ∧ n ≤ 2^s ∧
      Formed (original σ hs) (joined σ hs) joinTag ∧
      Queue.Compatible (original σ hs) (classify ∘ joinTag) ∧
      Queue.Compatible (joined σ hs) classify ∧
      (∀ r : Filler n 2, (joined σ hs).stop (.inr (.inl r)) =
        (joined σ hs).start (.inr (.inl r)) + 1) ∧
      (original σ hs).peak = n ∧ (joined σ hs).peak = n ∧
      opt (original σ hs) = n ∧
      (n:ℝ) < 2^37 * (opt (joined σ hs) - opt (original σ hs))^3 := by
  obtain ⟨σ,hl⟩ := some_order hn
  have hs : 0 < digits n := Nat.succ_pos _
  obtain ⟨h₁,h₂⟩ := digits_spec (by omega : 2 ≤ n)
  obtain ⟨ha,hb,hc⟩ := peaks σ hs
  obtain ⟨hq,hp⟩ := queue σ hs
  refine ⟨hs,σ,h₁,h₂,formed σ hs,hp,hq,pair_slots σ hs,ha,hb,hc,?_⟩
  have hv : (n:ℝ) < 2^37 * (excess n:ℝ)^3 := by exact_mod_cast (excess_spec hn).2.2.2
  rw [hc]
  push_cast at hl
  have he : (excess n:ℝ) ≤ opt (joined σ hs) - n := by linarith
  exact hv.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) he _)
    (by positivity))

end DSA.Join.Short
