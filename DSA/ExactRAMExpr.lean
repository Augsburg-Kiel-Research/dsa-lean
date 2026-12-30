/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMRows

@[expose] public section

namespace DSA.RAM.Exact

/-! A small expression language for the exact sweep. Operands
are evaluated using a bounded number of scratch registers. Array
access, multiplication, shifts and division will be charged on the
existing binary RAM. -/

abbrev Words := Array ℕ
abbrev Mem := ℕ → ℕ
def load (I : Words) (i : ℕ) := I[i]?.getD 0
def encodeInput (I : Words) : Input := I.map Int.ofNat

def Valid (B : ℕ) (I : Words) : Prop := ∀ j, load I j ≤ B
def Small (B : ℕ) (m : Mem) : Prop := ∀ j, m j ≤ B

def span (B : ℕ) := B.size + 2
def unit (B : ℕ) := span B ^ 3

theorem span_pos (B : ℕ) : 0 < span B := by unfold span; omega
theorem span_le (B : ℕ) : span B ≤ unit B := Nat.le_self_pow (by decide) _
theorem unit_pos (B : ℕ) : 0 < unit B := (span_pos B).trans_le (span_le B)

theorem nat_bits (x : ℕ) : bits x = x.size+1 := by simp [bits]
theorem short {x B : ℕ} (h : x ≤ B) : bits x ≤ span B := by
  have := Nat.size_le_size h
  rw [nat_bits,span]
  omega

theorem product (x y : ℕ) : bits (x*y:ℕ) ≤ bits x + bits y := by
  rw [nat_bits,nat_bits,nat_bits]
  have h : (x*y).size ≤ x.size+y.size := by
    refine Nat.size_le.mpr ?_
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) (Nat.size_le.mp le_rfl)
  omega

theorem sum (x y : ℕ) : bits (x+y:ℕ) ≤ bits x + bits y := by
  rw [nat_bits,nat_bits,nat_bits]
  have h₁ : x < 2^(x.size+y.size) := Nat.size_le.mp (by omega)
  have h₂ : y < 2^(x.size+y.size) := Nat.size_le.mp (by omega)
  have h : (x+y).size ≤ x.size+y.size+1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  omega

namespace Arith

def value (op : IntOperation) (x y : ℕ) : ℕ :=
  match op with
  | .add => x+y
  | .mul => x*y
  | .sub => x-y
  | .div => x/y
  | .mod => x%y
  | .shl => x*2^y

def safe (B : ℕ) (op : IntOperation) (x y : ℕ) : Prop :=
  match op with
  | .sub => y ≤ x
  | .div | .mod => 0 < y
  | .shl => 2^y ≤ B
  | _ => True

variable {B x y : ℕ} {op : IntOperation}

theorem correct (h : safe B op x y) :
    evaluateInt op x y = ↑(value op x y) := by
  cases op <;> simp only [evaluateInt,value] <;> try simp
  exact (Nat.cast_sub h).symm

theorem bound (h : safe B op x y) :
    bits (value op x y) ≤ bits x + bits y + span B := by
  have hx (z : ℕ) (hz : z ≤ x) : bits z ≤ bits x + bits y + span B := by
    rw [nat_bits,nat_bits]
    have := Nat.size_le_size hz
    omega
  cases op
  · exact (sum _ _).trans (Nat.le_add_right _ _)
  · exact hx _ (Nat.sub_le _ _)
  · exact (product _ _).trans (Nat.le_add_right _ _)
  · exact hx _ (Nat.div_le_self _ _)
  · exact hx _ (Nat.mod_le _ _)
  · exact (product _ _).trans (by have := short (B := B) (x := 2^y) h; omega)

theorem divisor (h : safe B op x y) (hd : op = .div ∨ op = .mod) : (y:ℤ) ≠ 0 := by
  have hy : 0 < y := by rcases hd with rfl | rfl <;> exact h
  omega

end Arith

inductive E where
  | lit (c : ℕ)
  | read (a : E)
  | get (a : E)
  | size (a : E)
  | bin (op : IntOperation) (a b : E)

namespace E

def val (I : Words) (m : Mem) : E → ℕ
  | .lit c => c
  | .get a => m (val I m a)
  | .read a => load I (val I m a)
  | .size a => (val I m a).size
  | .bin op a b => Arith.value op (val I m a) (val I m b)

def safe (B : ℕ) (I : Words) (m : Mem) : E → Prop
  | .lit _ => True
  | .get a => safe B I m a
  | .read a => safe B I m a ∧ val I m a < I.size
  | .size a => safe B I m a
  | .bin op a b => safe B I m a ∧ safe B I m b ∧ Arith.safe B op (val I m a) (val I m b)

def weight : E → ℕ
  | .lit c => bits c
  | .get _ | .read _ => 1
  | .size a => weight a
  | .bin _ a b => weight a + weight b + 1

variable {B : ℕ} {I : Words} {m : Mem} {e : E}

theorem val_bound (hI : Valid B I) (hm : Small B m) (h : safe B I m e) :
    bits (val I m e) ≤ weight e * span B := by
  induction e with
  | lit c => exact Nat.le_mul_of_pos_right _ (span_pos _)
  | get a _ => simpa [val,weight] using short (hm (a.val I m))
  | read a _ => simpa [val,weight] using short (hI (a.val I m))
  | size a ih =>
    have hh := Nat.size_le_size (show (a.val I m).size ≤ a.val I m from
      Nat.size_le.mpr Nat.lt_two_pow_self)
    apply le_trans _ (ih h)
    rw [val,nat_bits,nat_bits]
    omega
  | bin op a b ih hg =>
    rw [safe] at h
    rw [val,weight,add_mul,add_mul,one_mul]
    exact (Arith.bound h.2.2).trans (Nat.add_le_add_right
      (Nat.add_le_add (ih h.1) (hg h.2.1)) _)

end E

end DSA.RAM.Exact
