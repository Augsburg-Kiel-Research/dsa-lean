/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMRoundWidth
public import DSA.RAMRoundProgram

@[expose] public section

namespace DSA.RAM.Round

def budget (a b : ℕ) (e : ℤ) := bits a + bits b + bits e + bits (quotient a b e) + 1
def chargeBound (N : ℕ) := 100*N*((3*N).log2+1)^2

variable {a b : ℕ} {e : ℤ}

theorem overhead_bound (a b : ℕ) (e : ℤ) : overhead a b e ≤ 65*budget a b e := by
  unfold overhead budget
  have := width_size (a:ℤ)
  omega

theorem div_price {x y : ℤ} {N : ℕ} (h : bits x + bits y + bits (x/y) ≤ 3*N) :
    price .div x y ≤ 3*N*((3*N).log2+1)^2 := by
  have hl := Nat.le_of_lt_succ ((Nat.log2_lt (by unfold bits; omega :
    bits x + bits y + bits (x/y) ≠ 0)).mpr (h.trans_lt Nat.lt_log2_self))
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _)

theorem extra_bound (h : e < (a.size:ℤ)) (ha : 0 < a) (hb : 0 < b) :
    extra a b e ≤ 25*budget a b e + 3*budget a b e*((3*budget a b e).log2+1)^2 := by
  let N := budget a b e
  let u := top a e
  let v := bot b e
  let w := (u-1)/v
  have hu : bits (u:ℤ) ≤ N := by
    unfold u N budget
    have := width_top (e := e) ha hb
    have := width_bot h hb
    omega
  have hv : bits (v:ℤ) ≤ N := by unfold v N budget; have := width_bot h hb; omega
  have hx : bits ((u-1:ℕ):ℤ) ≤ N := by
    rw [width_nat] at hu ⊢
    exact (Nat.succ_le_succ (Nat.size_le_size (Nat.sub_le _ _))).trans hu
  have hw : bits (w:ℤ) ≤ N := by
    rw [width_nat] at hx ⊢
    exact (Nat.succ_le_succ (Nat.size_le_size (Nat.div_le_self _ _))).trans hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := full_values (b := b) h ha
  have hd : price .div ((u-1:ℕ):ℤ) (v:ℤ) ≤ 3*N*((3*N).log2+1)^2 := by
    apply div_price
    change ((u-1:ℕ):ℤ) / (v:ℤ) = (w:ℤ) at h₄
    rw [h₄]
    omega
  have hb₀ : bits 0 = 1 := rfl
  have hb₁ : bits 1 = 2 := rfl
  have hne : bits (-e) = bits e := by simp [bits]
  unfold extra
  dsimp only
  rw [h₁,h₂,h₃,h₄]
  have hs (x y : ℤ) : price .shl x y = bits x + bits y + bits (x * 2^y.toNat) := rfl
  have ht (x y : ℤ) : price .sub x y = bits x + bits y + bits (x-y) := rfl
  have hp (x y : ℤ) : price .add x y = bits x + bits y + bits (x+y) := rfl
  rw [hs,hs,ht,ht,hp,zero_sub,hne,h₁,h₂,h₃,h₅]
  dsimp only [w,v,u,N,budget] at hd hw hx hu hv ⊢
  omega

theorem run_spec (ha : 0 < a) (hb : 0 < b) (e : ℤ) :
    let s := runFor program #[a,b,e] 15
    s.status = .halted ∧ result s = [(quotient a b e:ℤ)] ∧ s.time ≤ chargeBound (budget a b e) := by
  have hop := overhead_bound a b e
  have hh : 90*budget a b e ≤ 90*budget a b e*((3*budget a b e).log2+1)^2 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have he : chargeBound (budget a b e) =
      90*budget a b e*((3*budget a b e).log2+1)^2 +
      10*budget a b e*((3*budget a b e).log2+1)^2 := by unfold chargeBound; ring
  dsimp only
  rw [he]
  by_cases h : (a.size:ℤ) ≤ e
  · obtain ⟨hs,ho,ht⟩ := shortcut a b e (by simpa using h)
    refine ⟨hs,?_,by omega⟩
    rw [ho,quotient,ite_eq_left h,Nat.cast_one]
  · have hl := lt_of_not_ge h
    obtain ⟨hs,ho,ht⟩ := full a b e (by simpa using hl) (by omega)
    have hx := extra_bound hl ha hb
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := full_values (b := b) hl ha
    refine ⟨hs,?_,?_⟩
    · rw [ho,h₁,h₂,h₃,h₄,h₅]
    · simp only [Nat.mul_assoc] at hx hh ⊢
      omega

end DSA.RAM.Round
