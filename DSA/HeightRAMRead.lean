/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.HeightRAMLevel

@[expose] public section

/-!
# Shared cursor and pair-reading routine for both passes

Register 2 is the end of the stream and register 3 points to the
next numerator. Register 8 keeps the reciprocal ceiling. Register 9
keeps the precision, taken as zero when the instance is empty.
-/
namespace DSA.RAM.Height
open Finset Block
open scoped DSA.RAM.Block
variable {n : ℕ} {X : Instance (Fin n)} {ε : ℚ}

def precision (n : ℕ) (ε : ℚ) := (8*n*d ε).size

structure Ready (X : Instance (Fin n)) (ε : ℚ) (i : ℕ) (s : State) : Prop where
  zero : s.reg 0 = 0
  one : s.reg 1 = 1
  limit : s.reg 2 = ↑(2*n+2:ℕ)
  cursor : s.reg 3 = ↑(2*i+2:ℕ)
  accuracy : s.reg 8 = d ε
  prec : s.reg 9 = precision n ε
  four : s.reg 10 = 4

def guard : Test 11 := ⟨.less,3,2⟩

def fetch : Code :=
  .atom (.inputWord 4 3) ▷ .atom (.intBinary .add 3 3 1) ▷
  .atom (.inputWord 5 3) ▷ .atom (.intBinary .add 3 3 1)

variable {s t : State} {i : ℕ}

theorem Ready.check (h : Ready X ε i s) (hi : i ≤ n) :
    (guard.eval s = true ↔ i < n) ∧ guard.cost s ≤ 2*W X ε+1 := by
  have hh := counter_test (by omega : 2*i+2 ≤ 2*n+2) h.cursor h.limit
  have hb : bits (2*n+2:ℕ) ≤ W X ε := fits' le_rfl
  exact ⟨hh.1.trans (by omega),hh.2.trans (by omega)⟩

theorem Ready.result (h : Ready X ε i s) {z : ℤ} (hr : Result s t z) : Ready X ε i t := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₈,h₉,h₁₀⟩
  constructor <;> rw [hr.reg] <;> first | assumption | decide

theorem Ready.update (h : Ready X ε i s) (z : ℤ) : Ready X ε i (s.put 7 z) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₈,h₉,h₁₀⟩
  constructor <;> simp [Frame.put,Function.update,h₀,h₁,h₂,h₃,h₈,h₉,h₁₀]

theorem Ready.send (h : Ready X ε i s) (z : ℤ) : Ready X ε i (s.send z) :=
  ⟨h.zero,h.one,h.limit,h.cursor,h.accuracy,h.prec,h.four⟩

theorem Ready.reset (h : Ready X ε i s) : Ready X ε 0 (s.put 3 2) := by
  rcases h with ⟨h₀,h₁,h₂,_,h₈,h₉,h₁₀⟩
  constructor <;> simp [Frame.put,Function.update,h₀,h₁,h₂,h₈,h₉,h₁₀]

def allowance (X : Instance (Fin n)) (ε : ℚ) (i : ℕ) :=
  W X ε + if h : i < n then Round.length X ⟨i,h⟩ else 0

theorem fetch_spec (h : Ready X ε i s) (hi : i < n) :
    let x := X.height ⟨i,hi⟩
    ∃ t, Exec (input X ε) fetch s t (fee (allowance X ε i)) ∧ Ready X ε (i+1) t ∧
      t.reg 7 = s.reg 7 ∧ t.out = s.out ∧ Args t x.num.natAbs x.den := by
  let I := input X ε
  let x := X.height ⟨i,hi⟩
  let s₁ := s.put 4 x.num
  let s₂ := s₁.put 3 ↑(2*i+3:ℕ)
  let s₃ := s₂.put 5 x.den
  let s₄ := s₃.put 3 ↑(2*i+4:ℕ)
  have he₁ := Exec.read I s 4 3 (2*i+2) h.cursor (by unfold I; rw [count];omega)
  unfold I at he₁
  rw [read_num X ε ⟨i,hi⟩] at he₁
  have he₂ := Exec.binary I s₁ .add 3 3 1 (by simp)
  have ha₁ : s₁.reg 3 = ↑(2*i+2:ℕ) := by simpa [s₁,Frame.put,Function.update] using h.cursor
  have hb₁ : s₁.reg 1 = 1 := by simpa [s₁,Frame.put,Function.update] using h.one
  have add (l : ℕ) : evaluateInt .add l 1 = ↑(l+1:ℕ) := by simp [evaluateInt]
  rw [ha₁,hb₁,add] at he₂
  have he₃ := Exec.read I s₂ 5 3 (2*i+3) (by simp [s₂,Frame.put])
    (by unfold I; rw [count];omega)
  unfold I at he₃
  rw [read_den X ε ⟨i,hi⟩] at he₃
  have he₄ := Exec.binary I s₃ .add 3 3 1 (by simp)
  have ha₃ : s₃.reg 3 = ↑(2*i+3:ℕ) := by simp [s₃,s₂,Frame.put,Function.update]
  have hb₃ : s₃.reg 1 = 1 := by simpa [s₃,s₂,Frame.put,Function.update] using hb₁
  rw [ha₃,hb₃,add] at he₄
  have hr : Ready X ε (i+1) s₄ := by
    rcases h with ⟨h₀,h₁,h₂,_,h₈,h₉,h₁₀⟩
    constructor <;> simp [s₄,s₃,s₂,s₁,Frame.put,Function.update,h₀,h₁,h₂,h₈,h₉,h₁₀]; omega
  refine ⟨s₄,(he₁.seq (he₂.seq (he₃.seq he₄))).weaken ?_,hr,?_,rfl,hr.zero,hr.one,?_,?_⟩
  · have cost (l : ℕ) : price .add l 1 = bits l + 2 + bits (l+1:ℕ) := by
      change bits l + bits 1 + bits ((l:ℤ)+1) = _
      rw [Nat.cast_add,Nat.cast_one]
      rfl
    apply le_trans _ (linear _)
    rw [cost,cost,allowance,dite_eq_left hi,Round.length]
    have := fits' (X := X) (ε := ε) (i := 2*i+2) (by omega)
    have := fits' (X := X) (ε := ε) (i := 2*i+3) (by omega)
    have := fits' (X := X) (ε := ε) (i := 2*i+4) (by omega)
    rw [show 2*i+2+1 = 2*i+3 by omega,show 2*i+3+1 = 2*i+4 by omega]
    have := capacity X ε
    omega
  · simp [s₄,s₃,s₂,s₁,Frame.put,Function.update]
  · simpa [s₄,s₃,s₂,s₁,Frame.put,Function.update,x] using (Round.repr_pos (X.pos ⟨i,hi⟩)).2
  · simp [s₄,s₃,Frame.put,Function.update,x]

theorem sum_allowance (X : Instance (Fin n)) (ε : ℚ) :
    ∑ i ∈ range n, allowance X ε i = n*W X ε + Round.volume X := by
  simp [allowance,← Fin.sum_univ_eq_sum_range,Round.volume,sum_add_distrib]

end DSA.RAM.Height
