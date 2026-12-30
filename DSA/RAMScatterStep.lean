/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMScatter

@[expose] public section

namespace DSA.RAM.Scatter
open Block Finset
open scoped DSA.RAM.Block
variable {n : ℕ} {a : ℕ → ℕ} {v : ℕ → ℤ}

theorem next {i : ℕ} (hi : i < n) (ha : a i < n) (hd : ∀ j < i, a j ≠ a i)
    {s : Frame 5} (h : Inv n a v i s) :
    ∃ y, Exec (source n a v) body s y (bill n v i) ∧ Inv n a v (i+1) y := by
  let I := source n a v
  let s₁ := s.put 3 (a i)
  let s₂ := s₁.put 0 ((2*i+1:ℕ):ℤ)
  let s₃ := s₂.put 4 (v i)
  let s₄ := s₃.put 0 ((2*i+2:ℕ):ℤ)
  have he₁ := Exec.read I s 3 0 (2*i) h.loc (by unfold I; rw [size];omega)
  unfold I at he₁
  rw [addr hi] at he₁
  have he₂ := Exec.binary I s₁ .add 0 0 1 (by simp)
  have ha₁ : s₁.reg 0 = ↑(2*i:ℕ) := by simpa [s₁,Frame.put,Function.update] using h.loc
  have hb₁ : s₁.reg 1 = 1 := by simpa [s₁,Frame.put,Function.update] using h.one
  have add (l : ℕ) : evaluateInt .add l 1 = ↑(l+1:ℕ) := by simp [evaluateInt]
  rw [ha₁,hb₁,add] at he₂
  have he₃ := Exec.read I s₂ 4 0 (2*i+1) (by simp [s₂,Frame.put])
    (by unfold I; rw [size];omega)
  unfold I at he₃
  rw [val hi] at he₃
  have he₄ := Exec.binary I s₃ .add 0 0 1 (by simp)
  have ha₃ : s₃.reg 0 = ↑(2*i+1:ℕ) := by simp [s₃,s₂,Frame.put,Function.update]
  have hb₃ : s₃.reg 1 = 1 := by simpa [s₃,s₂,Frame.put,Function.update] using hb₁
  rw [ha₃,hb₃,add] at he₄
  have he₅ := Exec.store I s₄ 3 4 (a i)
    (by simp [s₄,s₃,s₂,s₁,Frame.put,Function.update])
  have hv : s₄.reg 4 = v i := by simp [s₄,s₃,Frame.put,Function.update]
  rw [hv] at he₅
  refine ⟨s₄.write (a i) (v i),(he₁.seq (he₂.seq (he₃.seq (he₄.seq he₅)))).weaken ?_,?_⟩
  · have cost (l : ℕ) : price .add l 1 = bits l + 2 + bits (l+1:ℕ) := by
      change bits l + bits 1 + bits ((l:ℤ)+1) = _
      rw [Nat.cast_add,Nat.cast_one]
      rfl
    simp only [cost,bill]
    have := le_word (n := n) (i := a i) (by omega)
    have := le_word (n := n) (i := 2*i) (by omega)
    have := le_word (n := n) (i := 2*i+1) (by omega)
    have := le_word (n := n) (i := 2*i+1+1) (by omega)
    omega
  · refine ⟨?_,?_,?_,h.sent,?_⟩
    · simp [Frame.write,s₄,Frame.put,Nat.mul_add]
    · simpa [Frame.write,s₄,s₃,s₂,s₁,Frame.put,Function.update] using h.one
    · simpa [Frame.write,s₄,s₃,s₂,s₁,Frame.put,Function.update] using h.limit
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
      · simp [Frame.write]
      · simpa [Frame.write,s₄,s₃,s₂,s₁,Frame.put,Function.update,hd j hl] using h.saved j hl

end DSA.RAM.Scatter
