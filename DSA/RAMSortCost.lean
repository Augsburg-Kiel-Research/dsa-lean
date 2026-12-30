/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMTraffic

@[expose] public section

/-!
# Aggregate bit cost of all rational comparator calls

The clock is that of the fixed binary program. The bound includes all
the bits of every cross product. Scheduling and routing the records
are separate from the cost of the calls.
-/
namespace DSA.RAM.Network

variable {α : Type} (v : α → ℚ)

def weight (i : α) := bits (v i).num + bits (v i).den + 1

def call (e : α × α) := runFor compareProgram (words (v e.1) (v e.2)) 13

theorem call_result (e : α × α) :
    (call v e).status = .halted ∧ result (call v e) = [if v e.1 < v e.2 then 1 else 0] :=
  ⟨(compare_endpoint _ _).1,(compare_endpoint _ _).2.1⟩

def toll (e : α × α) := (call v e).time

def overhead (L : ℕ) := 68*((2*L).log2+1)^2

theorem toll_le {L : ℕ} (e : α × α) (h : pair (weight v) e ≤ L) :
    toll v e ≤ pair (weight v) e * overhead L := by
  let n := inputLength (words (v e.1) (v e.2))
  have he : n+2 = pair (weight v) e := by
    simp [n,inputLength,words,pair,weight]
    omega
  have hn : n ≤ L := by omega
  have hl : (2*n).log2 ≤ (2*L).log2 := by
    by_cases hz : 2*n = 0
    · simp [hz]
    · exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr
        ((Nat.mul_le_mul_left 2 hn).trans_lt Nat.lt_log2_self))
  apply (compare_endpoint (v e.1) (v e.2)).2.2.trans
  rw [overhead,← mul_assoc]
  exact Nat.mul_le_mul (show 8*n+60 ≤ pair (weight v) e*68 by omega)
    (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _)

theorem sum_toll (tr : List (α × α)) {L : ℕ} (h : mass (pair (weight v)) tr ≤ L) :
    mass (toll v) tr ≤ mass (pair (weight v)) tr * overhead L := by
  induction tr with
  | nil => simp [mass]
  | cons e tr ih =>
    simp only [mass,List.map_cons,List.sum_cons] at h ⊢
    rw [add_mul]
    exact Nat.add_le_add (toll_le v e ((Nat.le_add_right _ _).trans h))
      (ih ((Nat.le_add_left _ _).trans h))

theorem comparator_cost (k : ℕ) (xs : List α) :
    let B := k^2*mass (weight v) xs
    mass (toll v) (sortTrace v k xs) ≤ B * overhead B := by
  have h := traffic v (weight v) k xs
  exact (sum_toll v _ h).trans (Nat.mul_le_mul_right _ h)

end DSA.RAM.Network
