/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMProgram
public import DSA.RAMSortTime

@[expose] public section

namespace DSA.RAM.Sorting.Ranks
open Block Network
open scoped DSA.RAM.Block
variable {n L N : ℕ}

def factor := 100000 * (penalty program + penalty Scatter.restore) + 2
def work (u : ℕ) := u*(u.log2+2)^5

theorem cost_bound (n L : ℕ) :
    fuel n L + Scatter.routing n ≤ factor * work (padded n+L+1) := by
  let T := padded n+L+1
  let w := T.log2+2
  have hn := pad_lt n
  have hk : n.size ≤ w := by
    have hh := (Nat.le_log2 (by unfold T;omega : T ≠ 0)).mpr
      (show 2^n.size ≤ T by change padded n ≤ _; unfold T;omega)
    unfold w
    omega
  have h₁ := sort_cost (N := padded n) (L := L) hk
  have h₂ : budget (padded n) L ≤ 100000*T*w^5 := by
    unfold budget
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.pow_le_pow_right
      (by omega) (by decide))
  have h₃ := routing_le (M := L) hn.le
  have hs : fuel n L ≤ 100000*work T * penalty program + 1 := by
    unfold fuel timeBound
    rw [mul_assoc 100000 T] at h₁
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ h₁)
  have ht : Scatter.routing n ≤ 100000*work T * penalty Scatter.restore + 1 := by
    rw [mul_assoc 100000 T] at h₂
    exact h₃.trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ h₂))
  apply (Nat.add_le_add hs ht).trans
  have hw : 1 ≤ work T := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  change _ ≤ factor * work T
  unfold factor
  linarith

theorem records_size (v : Key) (n : ℕ) :
    padded n + total v n + 1 ≤ 16*(inputLength (input v n)+1) := by
  have hp := packed (keys v n) (padded n)
  have hh : total v n = inputLength (data v n) + padded n := volume_input hp
  have hi := Height.words_le (input v n)
  rw [(packed v n).size] at hi
  have := pad_le n
  have := data_cost v n
  omega

theorem polylog (h : N ≤ 16*L) : work N ≤ 16*4^5*work L := by
  have hw : N.log2+2 ≤ 4*(L.log2+2) := by
    by_cases hz : N = 0
    · simp [hz];omega
    have hn : N.log2 < L.log2+1+4 := by
      apply (Nat.log2_lt hz).mpr
      rw [pow_add,show 2^4 = 16 from rfl]
      have := Nat.lt_log2_self (n := L)
      omega
    omega
  apply (Nat.mul_le_mul h (Nat.pow_le_pow_left hw 5)).trans
  unfold work
  exact le_of_eq (by ring)

def time (B : ℕ) := factor * (16*4^5) * work (B+1)

theorem time_bound (v : Key) (n : ℕ) :
    fuel n (total v n) + Scatter.routing n ≤ time (inputLength (input v n)) := by
  unfold time
  rw [mul_assoc]
  exact (cost_bound n _).trans (Nat.mul_le_mul_left _ (polylog (records_size v n)))

/-- The two fixed RAM programs read the padded endpoint stream and
return the left and right ranks in request order. Both programs and
the intermediate stream are charged against the unpadded input. -/
theorem rank_endpoints (X : Instance (Fin n)) :
    let v := endpoint X
    let B := inputLength (input v (n+n))
    let u := first v (n+n)
    let z := second v (n+n)
    u.status = .halted ∧ z.status = .halted ∧ result z = output X ∧
      u.time + z.time ≤ time B := by
  obtain ⟨hu,hz,ho,ht⟩ := endpoint_spec X
  exact ⟨hu,hz,ho,ht.trans (time_bound _ _)⟩

end DSA.RAM.Sorting.Ranks
