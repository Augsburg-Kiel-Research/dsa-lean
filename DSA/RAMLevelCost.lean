/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMLevelProgram

@[expose] public section

namespace DSA.RAM.Round

theorem level_bound {a b : ℕ} : levelBase a b ≤ chargeBound (bits a + bits b + 1) := by
  let N := bits a + bits b + 1
  have hh : bits (a/b:ℕ) ≤ bits a := by
    rw [width_nat,width_nat]
    exact Nat.succ_le_succ (Nat.size_le_size (Nat.div_le_self _ _))
  have hs : bits (a/b).size ≤ bits (a/b:ℕ) := by simpa only [Int.natAbs_natCast] using width_size ((a/b:ℕ):ℤ)
  have he : bits ((a:ℤ)/b) ≤ bits a := by rw [← Int.natCast_ediv]; exact hh
  have hp : price .div a b ≤ 3*N*((3*N).log2+1)^2 := div_price (by unfold N; omega)
  have hl : 97*N ≤ 97*N*((3*N).log2+1)^2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hj : chargeBound N = 97*N*((3*N).log2+1)^2 + 3*N*((3*N).log2+1)^2 :=
    by unfold chargeBound; ring
  change levelBase a b ≤ chargeBound N
  rw [hj,levelBase]
  dsimp only [N] at hp hl ⊢
  omega

theorem level_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let s := runFor levelProgram #[a,b] 9
    s.status = .halted ∧ result s = [signedLevel a b] ∧ s.time ≤ chargeBound (bits a + bits b + 1) := by
  rcases lt_or_ge a b with h|h
  · obtain ⟨hs,ho,ht⟩ := low ha h
    exact ⟨hs,ho,(ht.trans level_bound).trans_eq (by rw [add_comm (bits b)])⟩
  · obtain ⟨hs,ho,ht⟩ := high hb h
    exact ⟨hs,ho,ht.trans level_bound⟩

theorem scale_spec {x : ℚ} (h : 0 < x) (n d : ℕ) :
    let s := runFor levelProgram #[x.num,x.den] 9
    s.status = .halted ∧ result s = [Near.exponent x n d + Near.precision n d] ∧
      s.time ≤ chargeBound (bits x.num + bits x.den + 1) := by
  obtain ⟨hp,he⟩ := repr_pos h
  have hh := level_spec (by omega : 0 < x.num.natAbs) x.den_pos
  rw [← signedLevel_eq h,sub_add_cancel]
  simpa only [← he] using hh

end DSA.RAM.Round
