/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.RAMSwap

@[expose] public section

namespace DSA.RAM.Sorting
open Block Network
open scoped DSA.RAM.Block

variable {I : Input} {s t : Store} {n i j l L : ℕ} {v : Key}

variable {a b d h : ℕ}

theorem mod_price (n L : ℕ) (ha : a ≤ 2*n+2) (hb : b ≤ 2*n+2) :
    price .mod a b ≤ 3*cap n*logCost n L := by
  let c := bits a + bits b + bits (evaluateInt .mod a b)
  have he : c ≤ 3*cap n := by
    have := short ha
    have := short hb
    have hh := short ((Nat.mod_le a b).trans ha)
    change bits a + bits b + bits ((a:ℤ)%b) ≤ _
    rw [← Int.natCast_emod]
    omega
  have hn : c ≠ 0 := by unfold c bits;omega
  have hl := Nat.le_of_lt_succ ((Nat.log2_lt hn).mpr (show c < 2 ^ ((3*(cap n+L)).log2+1)
    from (show c ≤ 3*(cap n+L) by omega).trans_lt Nat.lt_log2_self))
  exact Nat.mul_le_mul he (Nat.pow_le_pow_left (Nat.succ_le_succ hl) _)

def residue : Cmd :=
  .atom (.intBinary .add 11 5 5) ▷ .atom (.intBinary .add 13 4 4) ▷
  .atom (.intBinary .mod 11 6 11) ▷ .atom (.intBinary .mod 12 6 13) ▷
  .atom (.intBinary .add 12 12 5)

structure Checked (s : Store) (a h d : ℕ) : Prop where
  rd : s.reg 11 = ↑(a%(2*d):ℕ)
  rh : s.reg 12 = ↑(a%(2*h)+d:ℕ)
  twice : s.reg 13 = ↑(2*h:ℕ)

theorem doubled (a : ℕ) : evaluateInt .add a a = ↑(2*a:ℕ) := by simp [evaluateInt,two_mul]
theorem price_double (n : ℕ) (ha : a ≤ n) : price .add a a ≤ 3*cap n := by
  rw [add_price,← two_mul a]
  have := short (n := n) (i := a) (by omega)
  have := short (n := n) (i := 2*a) (by omega)
  omega

def selectCost (n L : ℕ) := 10*cap n + 5 + 2*(3*cap n*logCost n L)

theorem residue_spec (I : Input) (L : ℕ) (hc : Control s n h d a) (ha : a < n)
    (hd : 0 < d) (hd' : d ≤ n) (hh : 0 < h) (hh' : h ≤ n) :
    ∃ t, Exec I residue s t (selectCost n L) ∧ Same 7 s t ∧ Checked t a h d := by
  let t₁ := s.put 11 (2*d:ℕ)
  let t₂ := t₁.put 13 (2*h:ℕ)
  let t₃ := t₂.put 11 (a%(2*d):ℕ)
  let t₄ := t₃.put 12 (a%(2*h):ℕ)
  have hs₁ : Same 7 s t₁ := (Same.refl _ _).put 11 _ (by decide)
  have hs₂ : Same 7 s t₂ := hs₁.put 13 _ (by decide)
  have hs₃ : Same 7 s t₃ := hs₂.put 11 _ (by decide)
  have hs₄ : Same 7 s t₄ := hs₃.put 12 _ (by decide)
  have h₁ := Exec.binary I s .add 11 5 5 (by simp)
  rw [hc.stride,doubled] at h₁
  have h₂ := Exec.binary I t₁ .add 13 4 4 (by simp)
  rw [(hc.same hs₁).half,doubled] at h₂
  have he₂ : t₂.reg 11 = ↑(2*d:ℕ) := by simp [t₂,t₁,Frame.put,Function.update]
  have he₃ : t₃.reg 13 = ↑(2*h:ℕ) := by simp [t₃,t₂,Frame.put,Function.update]
  have mod (x y : ℕ) : evaluateInt .mod x y = ↑(x%y) := (Int.natCast_emod _ _).symm
  have h₃ := Exec.binary I t₂ .mod 11 6 11 (by rw [he₂];omega)
  rw [(hc.same hs₂).index,he₂,mod] at h₃
  have h₄ := Exec.binary I t₃ .mod 12 6 13 (by rw [he₃];omega)
  rw [(hc.same hs₃).index,he₃,mod] at h₄
  have h₅ := Exec.binary I t₄ .add 12 12 5 (by simp)
  rw [(hc.same hs₄).stride,show t₄.reg 12 = ↑(a%(2*h):ℕ) by simp [t₄,Frame.put],
    show evaluateInt .add (a%(2*h):ℕ) d = ↑(a%(2*h)+d:ℕ) by simp [evaluateInt]] at h₅
  refine ⟨_,(h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))).weaken ?_,hs₄.put 12 _ (by decide),?_⟩
  · have := price_double n hd'
    have := price_double n hh'
    have := mod_price (a := a) (b := 2*d) n L (by omega) (by omega)
    have := mod_price (a := a) (b := 2*h) n L (by omega) (by omega)
    have hm := Nat.mod_le a (2*h)
    have := short (n := n) (i := a%(2*h)) (by omega)
    have := short (n := n) (i := a%(2*h)+d) (by omega)
    have := short (n := n) (i := d) (by omega)
    rw [add_price (a%(2*h)) d,selectCost]
    omega
  · constructor <;> simp [t₄,t₃,t₂,Frame.put,Function.update]

end DSA.RAM.Sorting
