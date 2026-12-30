/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSortLength
public import DSA.RankRAMTime

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {k N T w : ℕ}

theorem bill_estimate (hn : N < T) (hl : L ≤ T) (hw : w = T.log2+2) :
    cap N ≤ 2*w ∧ divideCost N ≤ 100*w^3 ∧ logCost N (2*L) ≤ (4*w)^2 := by
  have hh := Ranks.cap_bound hn
  have := Nat.log2_le_self T
  have hc : cap N ≤ 2*w := by omega
  have hd : ((3*cap N).log2+1)^2 ≤ (4*w)^2 := by
    rw [hw]
    exact Ranks.log_bound (by omega)
  refine ⟨hc,?_,?_⟩
  · apply (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hc) hd).trans
    rw [show 3*(2*w)*(4*w)^2 = 96*w^3 by ring]
    exact Nat.mul_le_mul_right _ (by decide)
  · rw [hw]
    exact Ranks.log_bound (by omega)

theorem scan_estimate (hn : N < T) (hl : L ≤ T) (hw : w = T.log2+2) :
    unitCost N L ≤ 10000*T*w^3 := by
  obtain ⟨hc,hd,he⟩ := bill_estimate hn hl hw
  have hi : N ≤ T := hn.le
  have hj : N+1 ≤ T := hn
  calc
    _ ≤ 8*(2*w)+100*w^3+(T*(2*(2*w)+2) +
      (T*(10*(2*w)+5+2*(3*(2*w)*(4*w)^2) +
        ((12*(2*w+1)+((32*(2*w+1)+8*0)*(4*w)^2+(10*(2*w+1)+2*0)))+
          6*(2*w+1))+(3*(2*w)+1))+(8*(4*w)^2+2)*(2*T)))+15 := by
        unfold unitCost scanCost fixed rate selectCost swapCost bill
        gcongr
    _ ≤ _ := by
      have ht : 1 ≤ T := by omega
      have hp : 1 ≤ w := by omega
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hp
      rw [ha,hb]
      ring_nf
      omega

theorem sort_cost (hk : k ≤ (N+L+1).log2+2) :
    sortCost N k L + (7*cap N+3) + Ranks.budget N L ≤
    100000*(N+L+1)*((N+L+1).log2+2)^5 := by
  let T := N+L+1
  let w := T.log2+2
  have hn : N < T := by unfold T;omega
  have hl : L ≤ T := by unfold T;omega
  change k ≤ w at hk
  have hu := scan_estimate hn hl (rfl : w = T.log2+2)
  obtain ⟨hc,hd,_⟩ := bill_estimate hn hl (rfl : w = T.log2+2)
  have hi : N ≤ T := hn.le
  have hj : N+1 ≤ T := hn
  change _ + 10000*T*w^3 ≤ 100000*T*w^5
  calc
    _ ≤ (20+2*w+100*w^3) +
        ((T*(2*(2*w)+2)+T*(6*(2*w)+2))+
        (w+1)*((w+3)*(10000*T*w^3)))+(7*(2*w)+3)+10000*T*w^3 := by
      unfold sortCost labelsCost
      gcongr
    _ ≤ _ := by
      have ht : 1 ≤ T := by omega
      have hp : 2 ≤ w := by unfold w;omega
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hp
      rw [hb,ha]
      ring_nf
      omega

end DSA.RAM.Sorting
