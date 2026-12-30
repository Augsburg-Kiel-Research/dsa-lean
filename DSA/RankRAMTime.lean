/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RankRAMRecords

@[expose] public section

/-!
# Quasilinear scan and routing costs

The variable L can be any upper bound on the total weight of the padded
keys. No bound on the largest key is multiplied by the number of records.
-/
namespace DSA.RAM.Sorting.Ranks
open Block Network Finset
open scoped DSA.RAM.Block
variable {N n i j L : ℕ} {x : Table} {v : Key} {I : Input} {s t : Store}
variable {M T : ℕ}

def budget (N L : ℕ) := 10000*(N+L+1)*((N+L+1).log2+2)^3

theorem cap_bound (h : N < T) : cap N ≤ T.log2+2+1 := by
  simp only [cap,bits,Int.natAbs_natCast]
  apply Nat.succ_le_succ
  apply Nat.size_le.mpr
  rw [show T.log2+2 = T.log2+1+1 from rfl,pow_succ]
  have := Nat.lt_log2_self (n:=T)
  omega

theorem log_bound (h : i ≤ 32*T) : (i.log2+1)^2 ≤ (4*(T.log2+2))^2 := by
  apply Nat.pow_le_pow_left
  by_cases hi : i = 0
  · rw [hi,show Nat.log2 0 = 0 from rfl]
    omega
  have hh : i.log2 < T.log2+1+5 := by
    apply (Nat.log2_lt hi).mpr
    rw [pow_add,show 2^5 = 32 from rfl]
    have := Nat.lt_log2_self (n:=T)
    omega
  omega

theorem expense_le (h : L ≤ M) : expense N L ≤ budget N M := by
  apply (expense_bound N L).trans
  let T := N+M+1
  let k := T.log2+2
  have hn : N+1 ≤ T := by unfold T;omega
  have hm : L ≤ T := by unfold T;omega
  have hh : cap N ≤ k+1 := cap_bound hn
  have hk : 2 ≤ k := by unfold k;omega
  have hb : logCost N (2*L) ≤ (4*k)^2 := by
    apply log_bound
    unfold k at hh
    have := Nat.log2_le_self T
    omega
  have ha : 128*(N+1)*(cap N+1)+24*L ≤ 280*T*k := by
    have hh' : cap N+1 ≤ 2*k := by omega
    have h₁ := Nat.mul_le_mul hn hh'
    have h₂ := Nat.le_mul_of_pos_right T (by omega : 0 < k)
    linarith
  apply (Nat.mul_le_mul ha hb).trans
  change _ ≤ 10000*T*k^3
  calc
    _ = 4480*T*k^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem routing_le (hn : n ≤ N) :
    Scatter.routing n ≤ timeBound (Scatter.scatter ▷ Scatter.writeBack) (budget N M) := by
  unfold Scatter.routing timeBound
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul_right
  let T := N+M+1
  let k := T.log2+2
  have hn' : N+1 ≤ T := by unfold T;omega
  have ht : n+1 ≤ T := by omega
  have hk : 2 ≤ k := by unfold k;omega
  have hw : Scatter.word n ≤ k+1 :=
    (short (i:=2*n) (n:=N) (by omega)).trans (cap_bound hn')
  have hb : ((3*(Scatter.word n+3)).log2+1)^2 ≤ (4*k)^2 := by
    apply log_bound
    unfold k at hw
    have := Nat.log2_le_self T
    omega
  have ha : 48*(n+1)*(Scatter.word n+1) ≤ 96*T*k^3 := by
    have h₁ := Nat.mul_le_mul ht (show Scatter.word n+1 ≤ 2*k by omega)
    have h₂ := Nat.le_mul_of_pos_right (T*k) (by positivity : 0 < k^2)
    linarith
  have hc : 3*(Scatter.word n+3) * ((3*(Scatter.word n+3)).log2+1)^2 ≤ 144*T*k^3 := by
    apply (Nat.mul_le_mul (show 3*(Scatter.word n+3) ≤ 9*k by omega) hb).trans
    have := Nat.le_mul_of_pos_left (k^3) (by omega : 0 < T)
    linarith
  apply (Nat.add_le_add ha hc).trans
  change _ ≤ 10000*T*k^3
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem compose_le {b : Cmd} {c : ℕ} (hp : Packed I v N) (hs : Sorted v x N)
    (hn : n ≤ N) (h : Initial x N n s) (hb : Exec I b {} s c) (hl : volume v x N ≤ L) :
    let m := timeBound (b ▷ block) (c + budget N L)
    let u := runFor (b ▷ block).program I m
    let z := routed n (result u).toArray
    u.status = .halted ∧ z.status = .halted ∧ result z = (List.range n).map (rankZ v n) ∧
      u.time + z.time ≤ m + Scatter.routing n := by
  obtain ⟨t,he,hz,ho,ht⟩ := scan_restore hp hs hn h
  obtain ⟨hu,hu',hv⟩ := executes (hb.seq (he.weaken (expense_le hl)))
  dsimp only
  rw [hu']
  exact ⟨hu,hz,ho,Nat.add_le_add hv ht⟩

/-- The suffix outside the first n+n keys is unconstrained. In
particular, it may contain a count sentinel. -/
theorem endpoints_le {b : Cmd} {c : ℕ} {X : Instance (Fin n)}
    (hk : ∀ i : Fin (n+n), v i.val = Near.ends X (finSumFinEquiv.symm i))
    (hp : Packed I v N) (hs : Sorted v x N) (hn : n+n ≤ N) (h : Initial x N (n+n) s)
    (hb : Exec I b {} s c) (hl : volume v x N ≤ L) :
    let m := timeBound (b ▷ block) (c + budget N L)
    let u := runFor (b ▷ block).program I m
    let z := routed (n+n) (result u).toArray
    u.status = .halted ∧ z.status = .halted ∧ result z = output X ∧
      u.time + z.time ≤ m + Scatter.routing (n+n) := by
  rw [← endpoint_order X hk]
  exact compose_le hp hs hn h hb hl

end DSA.RAM.Sorting.Ranks
