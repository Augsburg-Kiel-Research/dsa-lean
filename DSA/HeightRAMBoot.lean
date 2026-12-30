/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMScan

@[expose] public section

/-!
# Computing the reciprocal tolerance and the number of precision bits
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

def start : Code :=
  .atom (.intConst 1 1) ▷ .atom (.inputSize 2) ▷ .atom (.intConst 3 2) ▷
  .atom (.inputWord 5 0) ▷ .atom (.inputWord 4 1) ▷ rounded

def configure : Code :=
  .atom (.intMove 8 6) ▷ .atom (.intBinary .sub 9 2 3) ▷ .atom (.intConst 10 4) ▷
  .atom (.intBinary .mul 9 9 10) ▷ .atom (.intBinary .mul 9 9 8) ▷ .atom (.bitLength 9 9)

structure Initial (n : ℕ) (ε : ℚ) (s : State) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  limit : s.reg 2 = ↑(2*n+2:ℕ)
  cursor : s.reg 3 = 2
  accuracy : s.reg 6 = d ε
  init : s.reg 7 = 0
  sent : s.out = []

theorem start_spec (X : Instance (Fin n)) (he : 0 < ε) :
    ∃ t, Exec (input X ε) start {} t (fee (3*(cost ε + W X ε))) ∧ Initial n ε t := by
  let I := input X ε
  let s₁ := ({} : State).put 1 1
  let s₂ := s₁.put 2 I.size
  let s₃ := s₂.put 3 2
  let s₄ := s₃.put 5 ε.num
  let s₅ := s₄.put 4 ε.den
  have h₁ := Exec.const I ({} : State) 1 1
  have h₂ := Exec.length I s₁ 2
  have h₃ := Exec.const I s₂ 3 2
  have h₄ := Exec.read I s₃ 5 0 0 rfl (by unfold I;rw [count];omega)
  have h₅ := Exec.read I s₄ 4 1 1 rfl (by unfold I;rw [count];omega)
  have hn := (Round.repr_pos he).1
  have ha : Args s₅ ε.den ε.num.natAbs :=
    ⟨rfl,rfl,rfl,(Round.repr_pos he).2⟩
  obtain ⟨t,ht,hr⟩ := rounded_spec (I := I) ha (e := 0) rfl ε.den_pos (by omega)
  unfold I at h₄ h₅
  rw [num] at h₄
  rw [den] at h₅
  refine ⟨_,(h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq ht))))).weaken ?_,?_⟩
  · have hh : bits ε.num.natAbs = bits ε.num := by simp only [bits,Int.natAbs_natCast]
    have hi : bits I.size ≤ W X ε := by unfold I;rw [count];exact fits' le_rfl
    have hu := width_mono (d_le he)
    have hl := capacity X ε
    have hq : Round.budget ε.den ε.num.natAbs 0 ≤ 2*(cost ε + W X ε) := by
      rw [Round.budget,accuracy he,hh,show bits 0 = 1 by rfl,cost]
      omega
    rw [show bits (0:ℕ) = 1 by rfl,show bits (1:ℕ) = 2 by rfl,
      show bits 1 = 2 by rfl,show bits 2 = 3 by rfl]
    have h := (Nat.add_le_add (linear (cost ε+W X ε)) (fee_mono hq)).trans
      (fee_add _ _)
    rw [show 3*(cost ε+W X ε) = cost ε+W X ε+2*(cost ε+W X ε) by omega]
    unfold cost at *
    omega
  · have hsize : s₅.reg 2 = ↑(2*n+2:ℕ) := by simp [s₅,s₄,s₃,s₂,I,Frame.put,Function.update,count]
    rw [accuracy he] at hr
    exact ⟨hr.reg _ (by decide) (by decide) (by decide),
      hr.reg _ (by decide) (by decide) (by decide),
      (hr.reg 2 (by decide) (by decide) (by decide)).trans hsize,
      hr.reg _ (by decide) (by decide) (by decide),hr.value,
      hr.reg _ (by decide) (by decide) (by decide),hr.out⟩

theorem wide_acc (X : Instance (Fin n)) (ε : ℚ) : bits (d ε) ≤ W X ε := by
  apply fits
  have := room X ε
  apply le_trans (Nat.le_succ (d ε))
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem wide_product (X : Instance (Fin n)) (ε : ℚ) :
    bits (8*n*d ε:ℕ) ≤ W X ε := by
  apply fits
  exact Nat.mul_le_mul (by have := room X ε;omega) (Nat.le_succ _)

theorem wide_size (X : Instance (Fin n)) (ε : ℚ) : bits (precision n ε) ≤ W X ε := by
  have h := Round.width_size ((8*n*d ε:ℕ):ℤ)
  rw [Int.natAbs_natCast] at h
  exact h.trans (wide_product _ _)

theorem configure_spec (X : Instance (Fin n)) {s : State} (h : Initial n ε s) :
    ∃ t, Exec (input X ε) configure s t (fee (5*W X ε)) ∧ Scanning X ε 0 t := by
  let I := input X ε
  let s₁ := s.put 8 (d ε)
  let s₂ := s₁.put 9 ↑(2*n:ℕ)
  let s₃ := s₂.put 10 4
  let s₄ := s₃.put 9 ↑(8*n:ℕ)
  let s₅ := s₄.put 9 ↑(8*n*d ε:ℕ)
  have h₁ := Exec.move I s 8 6
  rw [h.accuracy] at h₁
  have h₂ := Exec.binary I s₁ .sub 9 2 3 (by simp)
  have he : evaluateInt .sub ↑(2*n+2:ℕ) 2 = ↑(2*n:ℕ) := by simp [evaluateInt]
  rw [show s₁.reg 2 = ↑(2*n+2:ℕ) by simpa [s₁,Frame.put,Function.update] using h.limit,
    show s₁.reg 3 = 2 by simpa [s₁,Frame.put,Function.update] using h.cursor,he] at h₂
  have h₃ := Exec.const I s₂ 10 4
  have h₄ := Exec.binary I s₃ .mul 9 9 10 (by simp)
  have hm : evaluateInt .mul ↑(2*n:ℕ) 4 = ↑(8*n:ℕ) := by simp [evaluateInt];ring
  rw [show s₃.reg 9 = ↑(2*n:ℕ) by simp [s₃,s₂,Frame.put,Function.update],
    show s₃.reg 10 = 4 by simp [s₃,Frame.put],hm] at h₄
  have h₅ := Exec.binary I s₄ .mul 9 9 8 (by simp)
  rw [show s₄.reg 9 = ↑(8*n:ℕ) by simp [s₄,Frame.put],
    show s₄.reg 8 = d ε by simp [s₄,s₃,s₂,s₁,Frame.put,Function.update],
    show evaluateInt .mul ↑(8*n:ℕ) (d ε) = ↑(8*n*d ε:ℕ) by simp [evaluateInt]] at h₅
  have h₆ := Exec.size I s₅ 9 9
  rw [show s₅.reg 9 = ↑(8*n*d ε:ℕ) by simp [s₅,Frame.put],Int.natAbs_natCast] at h₆
  refine ⟨_,(h₁.seq (h₂.seq (h₃.seq (h₄.seq (h₅.seq h₆))))).weaken ?_,?_⟩
  · have hlim : bits (2*n+2:ℕ) ≤ W X ε := fits' le_rfl
    have hu : bits (2*n:ℕ) ≤ W X ε := fits' (by omega)
    have hv : bits (8*n:ℕ) ≤ W X ε :=
      fits ((by have := room X ε;omega : 8*n ≤ 32*N X ε).trans (Nat.le_mul_of_pos_right _ (by omega)))
    have hd := wide_acc X ε
    have hl := capacity X ε
    have hc₁ : price .mul (2*n:ℕ) 4 ≤ fee (2*W X ε) := by
      change price .mul (2*n:ℕ) (4:ℕ) ≤ _
      apply mult_price
      rw [show bits (4:ℕ) = 4 by rfl]
      omega
    have hc₂ : price .mul (8*n:ℕ) (d ε) ≤ fee (2*W X ε) := mult_price (by omega)
    have hh := (Nat.add_le_add (linear (W X ε)) ((Nat.add_le_add hc₁ hc₂).trans
      (fee_add _ _))).trans (fee_add _ _)
    rw [show 5*W X ε = W X ε + (2*W X ε+2*W X ε) by omega]
    have hs : price .sub (2*n+2:ℕ) 2 = bits (2*n+2:ℕ) + 3 + bits (2*n:ℕ) := by
      change _ + bits 2 + bits (evaluateInt .sub _ _) = _
      rw [he];rfl
    rw [hs,show bits 4 = 4 by rfl]
    have hw := wide_product X ε
    have hp := wide_size X ε
    unfold precision at hp
    omega
  · have init : (s₅.put 9 (precision n ε)).reg 7 = 0 := by
      simpa [s₅,s₄,s₃,s₂,s₁,Frame.put,Function.update] using h.init
    refine ⟨?_,?_,h.sent⟩
    · rcases h with ⟨hz,ho,hl,hc,_⟩
      constructor <;> simp [s₅,s₄,s₃,s₂,s₁,Frame.put,Function.update,hz,ho,hl,hc,precision]
    · exact ⟨fun _ hi => by omega,Or.inl ⟨rfl,init⟩⟩

end DSA.RAM.Height
