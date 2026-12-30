/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMFetch

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

def products : Cmd :=
  fetch 9 11 12 ▷ fetch 10 13 14 ▷
  .atom (.intBinary .mul 15 11 14) ▷ .atom (.intBinary .mul 16 13 12)

def bill (n L cost : ℕ) := (32*(cap n+1)+8*cost) * logCost n L

def crossProd (x y : ℚ) := x.num * y.den

theorem price_bound {x y : ℤ} {c : ℕ} (h : bits x + bits y ≤ c) (hl : c ≤ L) :
    price .mul x y ≤ 2*c * logCost n L := by
  apply (mul_price x y h).trans
  have hh : 2*c ≠ 0 := by unfold bits at h;omega
  have ht := Nat.le_of_lt_succ ((Nat.log2_lt hh).mpr (show 2*c < 2 ^ ((3*(cap n+L)).log2+1)
    from (show 2*c ≤ 3*(cap n+L) by omega).trans_lt Nat.lt_log2_self))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ ht) _)

theorem product_cost (v : Key) (n i j : ℕ) (hl : weight v i+weight v j ≤ L) :
    fetchCost v n i + (fetchCost v n j +
      (price .mul (v i).num (v j).den + 1 + (price .mul (v j).num (v i).den + 1))) ≤
        bill n L (weight v i+weight v j) := by
  let c := weight v i+weight v j
  have h₁ := price_bound (n := n) (x := (v i).num) (y := (v j).den)
    (by unfold weight;omega) hl
  have h₂ := price_bound (n := n) (x := (v j).num) (y := (v i).den)
    (by unfold weight;omega) hl
  have h₃ := Nat.le_mul_of_pos_right (32*(cap n+1)+4*c) (log_pos n L)
  have he : bill n L c = (32*(cap n+1)+4*c) * logCost n L + 2*c*logCost n L + 2*c*logCost n L := by
    unfold bill
    ring
  rw [fetchCost,fetchCost,he]
  unfold c at *
  omega

theorem multiply (h : Packed I v n) (hi : i < n) (hj : j < n)
    (ha : s.reg 9 = i) (hb : s.reg 10 = j) (h₁ : s.reg 1 = 1)
    (hl : weight v i + weight v j ≤ L) :
    ∃ t, Exec I products s t (bill n L (weight v i+weight v j)) ∧ Same 11 s t ∧
      t.reg 15 = crossProd (v i) (v j) ∧ t.reg 16 = crossProd (v j) (v i) := by
  obtain ⟨x,hx,hs,hx₁,hx₂⟩ := fetch_key h hi 9 11 12 ha h₁
    (l := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y,hy,ht,hy₁,hy₂⟩ := fetch_key h hj 10 13 14 ((hs.reg 10 (by decide)).trans hb)
    ((hs.reg 1 (by decide)).trans h₁) (l := 13) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp := Exec.binary I y .mul 15 11 14 (by simp)
  rw [ht.reg 11 (by decide),hx₁,hy₂] at hp
  let z := y.put 15 (crossProd (v i) (v j))
  have hz : Same 15 y z := (Same.refl _ _).put 15 _ (by decide)
  have hq := Exec.binary I z .mul 16 13 12 (by simp)
  rw [hz.reg 13 (by decide),hy₁,hz.reg 12 (by decide),ht.reg 12 (by decide),hx₂] at hq
  refine ⟨_,(hx.seq (hy.seq (hp.seq hq))).weaken (product_cost _ _ _ _ hl),?_,?_,?_⟩
  · exact (hs.trans ((ht.trans (hz.mono (by decide))).mono (by decide))).put 16 _ (by decide)
  · simp [Frame.put,Function.update,z]
  · simp [Frame.put,evaluateInt,crossProd]

end DSA.RAM.Sorting
