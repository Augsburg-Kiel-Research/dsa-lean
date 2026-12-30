/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMQuotient

@[expose] public section

/-!
# Inlined dyadic level, including the reciprocal branch
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

variable {I : Input} {s : State} {a b : ℕ}

def low : Code :=
  .atom (.intBinary .div 6 5 4) ▷ .atom (.bitLength 6 6) ▷ .atom (.intBinary .sub 6 0 6)

def high : Code :=
  .atom (.intBinary .div 6 4 5) ▷ .atom (.bitLength 6 6) ▷ .atom (.intBinary .sub 6 6 1)

def smaller : Test 11 := ⟨.less,4,5⟩
def level : Code := .cond smaller low high
def rank (x : ℚ) := Round.signedLevel x.num.natAbs x.den

theorem level_spec (hs : Args s a b) (ha : 0 < a) (hb : 0 < b) :
    ∃ t, Exec I level s t (fee (bits a+bits b+1)) ∧ Result s t (Round.signedLevel a b) := by
  have hc : smaller.cost s = bits a + bits b + 1 := by simp [smaller,Test.cost,hs.num,hs.den]
  have sub (x y : ℤ) : price .sub x y = bits x + bits y + bits (x-y) := rfl
  by_cases h : a < b
  · have hh : smaller.eval s = true := by simp [smaller,Test.eval,compareInt,hs.num,hs.den,h]
    let t := s.put 6 ((b/a:ℕ):ℤ)
    let u := t.put 6 (b/a).size
    have h₁ := Exec.binary I s .div 6 5 4 (by rw [hs.num];omega)
    rw [hs.den,hs.num,show evaluateInt .div b a = ((b/a:ℕ):ℤ) by simp [evaluateInt]] at h₁
    have h₂ := Exec.size I t 6 6
    rw [show t.reg 6 = ((b/a:ℕ):ℤ) by simp [t,Frame.put],Int.natAbs_natCast] at h₂
    have h₃ := Exec.binary I u .sub 6 0 6 (by simp)
    rw [show u.reg 6 = (b/a).size by simp [u,Frame.put],
      show u.reg 0 = 0 by simpa [t,u,Frame.put,Function.update] using hs.zero] at h₃
    refine ⟨_,(Exec.yes hh (h₁.seq (h₂.seq h₃))).weaken ?_,?_,?_,rfl⟩
    · rw [add_comm (bits a)]
      apply le_trans _ (Round.level_bound (a := b) (b := a))
      rw [hc,sub,zero_sub,show bits (-((b/a).size:ℤ)) = bits (b/a).size by simp [bits],
        show bits 0 = 1 by rfl,Round.levelBase]
      dsimp only; omega
    · simp [Frame.put,Round.signedLevel,h.not_ge,evaluateInt]
    · intro r _ _ hr
      simp [Frame.put,Function.update,t,u,hr]
  · have hh : smaller.eval s = false := by simp [smaller,Test.eval,compareInt,hs.num,hs.den,h]
    let t := s.put 6 ((a/b:ℕ):ℤ)
    let u := t.put 6 (a/b).size
    have h₁ := Exec.binary I s .div 6 4 5 (by rw [hs.den];omega)
    rw [hs.num,hs.den,show evaluateInt .div a b = ((a/b:ℕ):ℤ) by simp [evaluateInt]] at h₁
    have h₂ := Exec.size I t 6 6
    rw [show t.reg 6 = ((a/b:ℕ):ℤ) by simp [t,Frame.put],Int.natAbs_natCast] at h₂
    have h₃ := Exec.binary I u .sub 6 6 1 (by simp)
    rw [show u.reg 6 = (a/b).size by simp [u,Frame.put],
      show u.reg 1 = 1 by simpa [t,u,Frame.put,Function.update] using hs.one] at h₃
    refine ⟨_,(Exec.no hh (h₁.seq (h₂.seq h₃))).weaken ?_,?_,?_,rfl⟩
    · have hq : bits (((a/b).size:ℤ)-1) ≤ bits (a/b).size := by
        have hv := Nat.size_pos.mpr (Nat.div_pos (le_of_not_gt h) hb)
        rw [← Nat.cast_one (R := ℤ),← Nat.cast_sub hv]
        exact width_mono (Nat.sub_le _ _)
      apply le_trans _ (Round.level_bound (a := a) (b := b))
      rw [hc,sub,show bits 1 = 2 by rfl,Round.levelBase]
      dsimp only; omega
    · simp [Frame.put,Round.signedLevel,le_of_not_gt h,evaluateInt]
    · intro r _ _ hr
      simp [Frame.put,Function.update,t,u,hr]

theorem rank_mono {x y : ℚ} (hx : 0 < x) (h : x ≤ y) : rank x ≤ rank y := by
  have hy := hx.trans_le h
  have eq {x : ℚ} (hx : 0 < x) : rank x = if 1 ≤ x then
      (Box.Algorithm.level x 1:ℤ) else -((Box.Algorithm.level 1 x + 1:ℕ):ℤ) := by
    have hh := Round.signedLevel_eq hx 1 1
    unfold Near.exponent at hh
    exact sub_left_inj.mp hh
  rw [eq hx,eq hy]
  split <;> split
  · exact Int.ofNat_le.mpr (log_mono (Nat.floor_mono (div_le_div_of_nonneg_right h zero_le_one)))
  · linarith
  · omega
  · exact neg_le_neg (Int.ofNat_le.mpr (Nat.succ_le_succ (log_mono (Nat.floor_mono
      (one_div_le_one_div_of_le hx h)))))

theorem rank_fits (X : Instance (Fin n)) (ε : ℚ) (i : Fin n) : bits (rank (X.height i)) ≤ W X ε := by
  have hv : Round.volume X ≤ N X ε := by unfold N; rw [pair_sum]; omega
  have hl : Round.length X i ≤ Round.volume X :=
    single_le_sum (f := Round.length X) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hh : (rank (X.height i)).natAbs ≤ N X ε := by
    apply le_trans (Round.signedLevel_le _ _)
    simp only [Round.length,bits,Int.natAbs_natCast] at hl
    omega
  simpa only [bits,Int.natAbs_natCast] using fits (hh.trans (padded X ε))

end DSA.RAM.Height
