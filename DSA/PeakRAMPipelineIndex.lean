/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.PeakRAMPipelineCopy
@[expose] public section

namespace DSA.RAM.Peak.Pipeline.Bank
open Exact Exact.Term Block Grouping
open scoped DSA.RAM.Block

/-! Transfer offsets are ordinary RAM computations. Half cuts use the
size of the screened stream. Problem cuts read the job count in that
stream's first word and compute the number of records to pass on. -/

variable {T x : ℕ} {I : Input}

inductive Index where
  | fixed (d : ℕ)
  | middle
  | problem

def index (c : Index) (I : Input) : ℕ :=
  match c with
  | .fixed j => j
  | .middle => (I.size+1)/2
  | .problem => 2+3*Pipeline.count I.toList

def Good (c : Index) (I : Input) : Prop :=
  match c with
  | .fixed j => j ≤ 5
  | .middle => True
  | .problem => ∃ a : ℕ, I[0]? = some ↑a ∧ 2+3*a ≤ I.size

def initial (I : Input) : Frame 8 := (({} : Frame 8).put 1 1).put 3 I.size
def init : Block 8 := .atom (.intConst 1 1) ▷ .atom (.inputSize 3)

theorem init_spec (h : I.size ≤ T) : Exec I init {} (initial I) (Q T+6) := by
  apply ((Exec.const I {} 1 1).seq (Exec.length _ _ 3)).weaken
  have := small (show I.size ≤ T+1 by omega)
  rw [show bits 1 = 2 from rfl];omega

def pivot : Index → Block 8
  | .fixed d => .atom (.intConst 6 d)
  | .middle =>
    .atom (.intBinary .add 6 3 1) ▷ .atom (.intConst 7 2) ▷ .atom (.intBinary .div 6 6 7)
  | .problem =>
    .atom (.inputWord 7 0) ▷ .atom (.intBinary .add 6 7 7) ▷
    .atom (.intBinary .add 6 6 7) ▷ .atom (.intConst 7 2) ▷ .atom (.intBinary .add 6 7 6)

structure At (I : Input) (x : ℕ) (s : Frame 8) : Prop where
  one : s.reg 1 = 1
  top : s.reg 3 = I.size
  zero : s.reg 4 = 0
  pivot : s.reg 6 = x
  out : s.out = []

theorem pos (T : ℕ) : 5 ≤ Q T := by unfold Q;omega
theorem cube (T : ℕ) : Q T ≤ Q T ^ 3 := Nat.le_self_pow (by decide) _

theorem middle_spec (h : I.size ≤ T) :
    ∃ t, Exec I (pivot .middle) (initial I) t (160*Q T ^ 3) ∧ At I ((I.size+1)/2) t := by
  let a := (initial I).put 6 (↑(I.size+1:ℕ))
  let b := a.put 7 2
  have ha := Exec.binary I (initial I) .add 6 3 1 (by simp)
  have he : evaluateInt .add I.size 1 = ↑(I.size+1:ℕ) := by simp [evaluateInt]
  rw [show (initial I).reg 3 = I.size from rfl,show (initial I).reg 1 = 1 from rfl,he] at ha
  have hb := Exec.const I a 7 2
  have hc := Exec.binary I b .div 6 6 7 (by simp [b,Frame.put])
  have hd : (↑(I.size+1:ℕ):ℤ)/2 = ↑((I.size+1)/2:ℕ) := by
    rw [Int.natCast_ediv];rfl
  rw [show b.reg 6 = ↑(I.size+1:ℕ) from rfl,show b.reg 7 = 2 from rfl,
    show evaluateInt .div (I.size+1:ℕ) 2 = ↑((I.size+1)/2:ℕ) from hd] at hc
  refine ⟨_,(ha.seq (hb.seq hc)).weaken ?_,?_⟩
  · have h₁ := small (show I.size ≤ T+1 by omega)
    have h₂ := small (show I.size+1 ≤ T+1 by omega)
    have h₃ := small (show (I.size+1)/2 ≤ T+1 by omega)
    have hp := pos T
    have hh := Round.div_price (x := ↑(I.size+1:ℕ)) (y := 2) (N := Q T)
      (by rw [hd,show bits 2 = 3 from rfl];omega)
    have hl : (3*Q T).log2+1 ≤ 3*Q T :=
      (Nat.log2_lt (by omega : 3*Q T ≠ 0)).mpr Nat.lt_two_pow_self
    have hm := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2))
    rw [show 3*Q T*(3*Q T)^2 = 27*Q T^3 by ring] at hm
    rw [show price .add I.size 1 = bits I.size + 2 + bits (I.size+1:ℕ) by
      rw [price,he];rfl,show bits 2 = 3 from rfl]
    have := cube T
    omega
  constructor <;> rfl

theorem problem_spec (h : I.size ≤ T) (hg : Good .problem I) :
    ∃ t, Exec I (pivot .problem) (initial I) t (160*Q T ^ 3) ∧ At I (index .problem I) t := by
  obtain ⟨x,hx,hs⟩ := hg
  have hi : 0 < I.size := by omega
  have hh : I[0] = ↑x := by simpa [hi] using hx
  have hy : Pipeline.count I.toList = x := by
    simp [Pipeline.count,List.headD_eq_head?_getD,List.head?_eq_getElem?,hx]
  let a := (initial I).put 7 (↑x)
  let b := a.put 6 (↑(2*x:ℕ))
  let c := b.put 6 (↑(3*x:ℕ))
  let d := c.put 7 2
  have ha := Exec.read I (initial I) 7 0 0 rfl hi
  rw [hh] at ha
  have hb := Exec.binary I a .add 6 7 7 (by simp)
  have hc := Exec.binary I b .add 6 6 7 (by simp)
  have hd := Exec.const I c 7 2
  have he := Exec.binary I d .add 6 7 6 (by simp)
  have e₂ : evaluateInt .add x x = ↑(2*x:ℕ) := by simp [evaluateInt,two_mul]
  have e₃ : evaluateInt .add (2*x:ℕ) x = ↑(3*x:ℕ) := by simp [evaluateInt];ring
  have e₄ : evaluateInt .add 2 (3*x:ℕ) = ↑(2+3*x:ℕ) := by simp [evaluateInt]
  rw [show a.reg 7 = ↑x from rfl,e₂] at hb
  rw [show b.reg 6 = ↑(2*x:ℕ) from rfl,show b.reg 7 = ↑x from rfl,e₃] at hc
  rw [show d.reg 7 = 2 from rfl,show d.reg 6 = ↑(3*x:ℕ) from rfl,e₄] at he
  refine ⟨_,(ha.seq (hb.seq (hc.seq (hd.seq he)))).weaken ?_,?_⟩
  · have := small (show x ≤ T+1 by omega)
    have := small (show 2*x ≤ T+1 by omega)
    have := small (show 3*x ≤ T+1 by omega)
    have := small (show 2+3*x ≤ T+1 by omega)
    have := pos T
    have := cube T
    simp only [price,e₂,e₃,e₄,show bits 2 = 3 from rfl,show bits (0:ℕ) = 1 from rfl]
    omega
  rw [index,hy]
  constructor <;> rfl

theorem pivot_spec {c : Index} (h : I.size ≤ T) (hg : Good c I) :
    ∃ t, Exec I (pivot c) (initial I) t (160*Q T ^ 3) ∧ At I (index c I) t ∧
      bits (index c I) ≤ Q T := by
  cases c with
  | fixed d =>
    have hh : bits d ≤ Q T := (Height.width_mono (show d ≤ 5 from hg)).trans
      ((by decide : bits (5:ℕ) ≤ 5).trans (pos T))
    have := cube T
    exact ⟨_,(Exec.const I (initial I) 6 d).weaken (by have := pos T;omega),
      ⟨rfl,rfl,rfl,rfl,rfl⟩,hh⟩
  | middle =>
    obtain ⟨t,ht,he⟩ := middle_spec h
    exact ⟨_,ht,he,small (by rw [index];omega)⟩
  | problem =>
    obtain ⟨t,ht,he⟩ := problem_spec h hg
    obtain ⟨x,hx,hs⟩ := hg
    have hy : Pipeline.count I.toList = x := by
      simp [Pipeline.count,List.headD_eq_head?_getD,List.head?_eq_getElem?,hx]
    exact ⟨_,ht,he,small (by rw [index,hy];omega)⟩

end DSA.RAM.Peak.Pipeline.Bank
