/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.JoinFamily
public import DSA.Hardness.JoinIntFamily

@[expose] public section

/-!
# Unbounded families for the two joining lower bounds

The quantified conclusions use only the instances, the designated
operation and their common peak. In the integer case a single final
height works for arbitrarily large peaks.
-/

namespace DSA.Hardness.Joining
open Join

theorem families (n : ℕ) :
    ∃ m ℓ L z, n ≤ m ∧ Family m ℓ L z := by
  let ℓ := 2*n+8
  let m := (3^ℓ+1)/2
  have large := (Nat.lt_two_pow_self (n := ℓ)).trans_le
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) ℓ)
  have odd (k : ℕ) : 3^k % 2 = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  have parity := odd ℓ
  have hl : ℓ = 2*n+8 := rfl
  refine ⟨m,ℓ,Nat.clog 2 m,max 1 (Nat.clog 3 (Nat.clog 2 m)),?_,?_,?_,rfl,rfl⟩ <;>
    unfold m <;> omega

/-- Joining unit pairs of minimum height on one designated queue. -/
theorem shortest_pairs (n : ℕ) :
    ∃ (I J A : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype A)
      (X : Instance I) (Y : Instance J) (f : I → J) (t : J → A) (a : A),
      Operation X Y f t a 1 ∧ (∃ j, t j = a) ∧ X.peak = Y.peak ∧
      (n : ℚ) ≤ X.peak ∧ Fintype.card A ≤ 26*Nat.clog 2 ⌊X.peak⌋₊ ∧
      opt X + (X.peak : ℝ)/(114240*Nat.clog 2 ⌊X.peak⌋₊) ≤ opt Y := by
  obtain ⟨m,ℓ,L,z,hn,p⟩ := families n
  obtain ⟨I,J,A,fi,fj,fa,X,Y,f,t,a,op,existsA,labels,eq,lo,_,gap⟩ := p.result
  have mp : (m : ℚ) ≤ X.peak := by
    apply le_trans _ lo
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (show m*2 ≤ K m by unfold K; have := p.size; omega)
  have le : L ≤ Nat.clog 2 ⌊X.peak⌋₊ := p.bits.trans_le (Nat.clog_mono_right 2 (Nat.le_floor mp))
  refine ⟨I,J,A,fi,fj,fa,X,Y,f,t,a,op,existsA,eq,(Nat.cast_le.mpr hn).trans mp,
    labels.trans (Nat.mul_le_mul_left _ le),le_trans ?_ gap⟩
  have := p.standard.pos
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (Rat.cast_nonneg.mpr X.peak_nonneg)
    (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num)))

/-- In the integer variant, the same final height recurs infinitely often. -/
theorem integer_pairs :
    ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ ∀ n : ℕ, ∃ N ≥ n,
      UnitGain r N ((N : ℝ)/(285600*Nat.clog 2 N)) := by
  apply fixed_unit (fun N => (N : ℝ)/(285600*Nat.clog 2 N))
  intro n
  obtain ⟨m,ℓ,L,z,hn,p⟩ := families n
  obtain ⟨_,_,_,hq,hw,_,bad⟩ := Family.data m
  exact ⟨K m,by unfold K; have := p.size; omega,p.integer_log hq hw bad⟩

end DSA.Hardness.Joining
