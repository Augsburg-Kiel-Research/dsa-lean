/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinShortest
public import DSA.JoinOneSlot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Central queues in the one-slot example

The two orders forcing the cube-root excess require many lists in
common endpoint order. This quantifies the queue count of the central
requests alone, irrespective of how either set of fillers is labeled.
-/

namespace DSA.Join.Short
open Finset
open scoped Classical

variable {n s k : ℕ} (σ : Equiv.Perm (Fin n)) (hs : 0 < s)

/-- Arrival ranks are the labels themselves. Departures are in the
reverse of the second permutation. -/
def EndpointLists (tag : Fin n → Fin k) : Prop :=
  ∀ i j, tag i = tag j → i < j → σ.symm j ≤ σ.symm i

private theorem central_iff (i : Job n s) :
    i ∈ (joined σ hs).live n ↔ ∃ j : Fin n, i = .inl j := by
  rw [Instance.mem_live,active]
  rcases i with c|r|u <;> simp only [first,last,Sum.elim_inl,Sum.elim_inr,
    Sum.inl.injEq,reduceCtorEq] <;> simp <;> omega

private theorem left_height (i : Job n s) (hi : i ∈ Pivot.side (joined σ hs) n false) :
    (joined σ hs).height i = 2 := by
  rw [Pivot.left] at hi
  change ((last σ i : ℕ) : ℚ) ≤ n at hi
  have he : last σ i ≤ n := by exact_mod_cast hi
  rcases i with c|r|u <;> simp [joined,last,width] at * <;> omega

private theorem right_height (i : Job n s) (hi : i ∈ Pivot.side (joined σ hs) n true) :
    (joined σ hs).height i = s := by
  rw [Pivot.right] at hi
  change (n : ℚ) < ((first i : ℕ) : ℚ) at hi
  have he : n < first i := by exact_mod_cast hi
  rcases i with c|r|u <;> simp [joined,first,width] at * <;> omega

/-- Two sets of one-slot fillers with a common central endpoint cover. -/
theorem endpoint_bound {tag : Fin n → Fin k} (h : EndpointLists σ tag) :
    opt (joined σ hs) - opt (original σ hs) ≤ (2*(k : ℝ)+1) * max 2 (s : ℝ) := by
  let g : Job n s → ℕ := Sum.elim (fun i => (tag i).val) (fun _ => 0)
  have ho : Pivot.Ordered (joined σ hs) n g := by
    intro i hi j hj he
    obtain ⟨u,rfl⟩ := (central_iff σ hs i).mp hi
    obtain ⟨v,rfl⟩ := (central_iff σ hs j).mp hj
    intro huv
    dsimp only [joined] at huv ⊢
    have hu : first (.inl u : Job n s) < first (.inl v : Job n s) := by
      exact_mod_cast huv
    have hb := h u v (Fin.ext he) (by simp [first] at hu; exact hu)
    suffices last σ (.inl u : Job n s) ≤ last σ (.inl v : Job n s) by exact_mod_cast this
    simp only [last,Sum.elim_inl]
    omega
  have ha (i : Job n s) (hi : i ∈ (joined σ hs).live n) : g i ∈ range k := by
    obtain ⟨c,rfl⟩ := (central_iff σ hs i).mp hi
    exact mem_range.mpr (tag c).isLt
  have hh := opt_le (Pivot.endpoint_orders (by decide : (0:ℚ)<2) (Nat.cast_pos.mpr hs)
    (left_height σ hs) (right_height σ hs) ho _ ha)
  rw [(peaks σ hs).2.1,card_range] at hh
  rw [(peaks σ hs).2.2]
  push_cast at hh ⊢
  linarith

private theorem queue_count {x : ℝ} (hn : (n : ℝ) < 2^37 * x^3)
    (hs' : 2 ≤ s) (hk : 0 < k) (hx : x ≤ (2*(k : ℝ)+1) * max 2 (s : ℝ)) :
    (n : ℝ)^(1/3 : ℝ) / (24576 * s) < k := by
  have two : (2 : ℝ) ≤ s := by exact_mod_cast hs'
  have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [max_eq_right two] at hx
  have hu : x ≤ 3 * (k : ℝ) * s :=
    hx.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have pos : 0 < (s : ℝ) := by linarith
  have lo : 0 < x := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 2^37 by norm_num)
      (show x^3 ≤ 0 by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
    exact (Nat.cast_nonneg n).not_gt (hn.trans_le this)
  have hc : (n : ℝ) < ((k : ℝ) * (24576 * s))^3 := by
    calc
      _ < _ := hn
      _ ≤ (8192 : ℝ)^3 * (3 * k * s)^3 :=
        mul_le_mul (by norm_num) (pow_le_pow_left₀ lo.le hu _) (by positivity) (by positivity)
      _ = _ := by ring
  rw [div_lt_iff₀ (by positivity)]
  have h := Real.rpow_lt_rpow (Nat.cast_nonneg _) hc (by norm_num : (0 : ℝ) < 1/3)
  rwa [← Real.rpow_natCast_mul (by positivity),show ((3 : ℕ) : ℝ) * (1/3) = 1 by norm_num,
    Real.rpow_one] at h

theorem digits_eq_clog (hn : 2 ≤ n) : digits n = Nat.clog 2 n := by
  obtain ⟨hl,hu⟩ := digits_spec hn
  have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hl
  have := Nat.clog_le_of_le_pow hu
  omega

/-- Some order forces the one-slot joining loss and simultaneously
requires more than n^(1/3)/(24576 ⌈log₂ n⌉) central queues. -/
theorem many_queues (n : ℕ) (hn : 2^128 < n) :
    ∃ (hs : 0 < digits n) (σ : Equiv.Perm (Fin n)),
      (n : ℝ) < 2^37 * (opt (joined σ hs) - opt (original σ hs))^3 ∧
      ∀ {k : ℕ} (tag : Fin n → Fin k), EndpointLists σ tag →
        (n : ℝ)^(1/3 : ℝ) / (24576 * Nat.clog 2 n) < k := by
  obtain ⟨hs,σ,_,_,_,_,_,_,_,_,_,loss⟩ := shortest_pairs n hn
  refine ⟨hs,σ,loss,?_⟩
  intro k tag ordered
  have hk : 0 < k := (tag ⟨0,by omega⟩).pos
  rw [← digits_eq_clog (show 2 ≤ n by omega)]
  exact queue_count loss (excess_spec hn).1 hk (endpoint_bound σ hs ordered)

end DSA.Join.Short
