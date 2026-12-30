/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMCheck

@[expose] public section

namespace DSA.RAM.Exact

/-! Proof rules for the natural-number fragment. Each invocation
discharges sign, divisor, address and value bounds. The arithmetic
rules also check that the intermediate scratch space is sufficient. -/

variable {a b : E} {B x y z : ℕ} {I : Words} {m n o : Mem}

instance : Add E := ⟨E.bin .add⟩
instance : Mul E := ⟨E.bin .mul⟩
instance : Sub E := ⟨E.bin .sub⟩
instance : Div E := ⟨E.bin .div⟩
instance : Mod E := ⟨E.bin .mod⟩

def reg (i : ℕ) := E.get (.lit i)
def power (e : E) := E.bin .shl (.lit 1) e

def Term (B : ℕ) (I : Words) (m : Mem) (e : E) (x : ℕ) :=
  e.safe B I m ∧ e.val I m = x

namespace Term

theorem lit (x : ℕ) : Term B I m (.lit x) x := ⟨trivial,rfl⟩
theorem register {i : ℕ} (h : m i = x) : Term B I m (reg i) x := ⟨trivial,h⟩
theorem eq (u : Term B I m a x) (h : x = y) : Term B I m a y := h ▸ u

theorem get (u : Term B I m a x) (h : m x = y) : Term B I m (.get a) y :=
  ⟨u.1,by rw [E.val,u.2,h]⟩

theorem read (u : Term B I m a x) (h : x < I.size) (v : load I x = y) :
    Term B I m (.read a) y :=
  ⟨⟨u.1,u.2 ▸ h⟩,by rw [E.val,u.2,v]⟩

theorem size (u : Term B I m a x) : Term B I m (.size a) x.size :=
  ⟨u.1,by rw [E.val,u.2]⟩

theorem op (o : IntOperation) (u : Term B I m a x) (v : Term B I m b y)
    (h : Arith.safe B o x y) : Term B I m (.bin o a b) (Arith.value o x y) := by
  refine ⟨⟨u.1,v.1,?_⟩,?_⟩
  · rw [u.2,v.2]; exact h
  · rw [E.val,u.2,v.2]

theorem add (u : Term B I m a x) (v : Term B I m b y) : Term B I m (a+b) (x+y) :=
  op .add u v trivial
theorem mul (u : Term B I m a x) (v : Term B I m b y) : Term B I m (a*b) (x*y) :=
  op .mul u v trivial
theorem sub (u : Term B I m a x) (v : Term B I m b y) (h : y ≤ x) :
    Term B I m (a-b) (x-y) := op .sub u v h
theorem div (u : Term B I m a x) (v : Term B I m b y) (h : 0 < y) :
    Term B I m (a/b) (x/y) := op .div u v h
theorem mod (u : Term B I m a x) (v : Term B I m b y) (h : 0 < y) :
    Term B I m (a%b) (x%y) := op .mod u v h
theorem pow (u : Term B I m a x) (h : 2^x ≤ B) :
    Term B I m (power a) (2^x) :=
  (op .shl (lit 1) u h).eq (one_mul _)

theorem save (u : Term B I m a x) (v : Term B I m b y) (h : y ≤ B)
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Runs B I (set a b) m (write m x y) 1 :=
  Runs.save u.1 v.1 u.2 v.2 h fa fb

theorem assign (u : Term B I m a x) (i : ℕ) (h : x ≤ B)
    (fa : Fit a := by decide) (fi : Fit (.lit i) := by decide) :
    Runs B I (set (.lit i) a) m (write m i x) 1 :=
  (lit i).save u h fi fa

theorem equal (u : Term B I m a x) (v : Term B I m b y)
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Checks B I m (branch .equal a b) (x = y) 1 :=
  Checks.atom _ u.1 v.1 (by simp [compareInt,u.2,v.2]) fa fb

theorem lt (u : Term B I m a x) (v : Term B I m b y)
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Checks B I m (branch .less a b) (x < y) 1 :=
  Checks.atom _ u.1 v.1 (by simp [compareInt,u.2,v.2]) fa fb

theorem le (u : Term B I m a x) (v : Term B I m b y)
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Checks B I m (branch .lessEqual a b) (x ≤ y) 1 :=
  Checks.atom _ u.1 v.1 (by simp [compareInt,u.2,v.2]) fa fb

end Term

open Term
open scoped DSA.RAM.Block

def inc (i : ℕ) := set (.lit i) (reg i + E.lit 1)
def zero (i : ℕ) := set (.lit i) (.lit 0)
def scan (i : ℕ) (bound : E) (c : Cmd) := zero i ▷ loop (reg i) bound (c ▷ inc i)

theorem bump {i : ℕ} (h : m i = x) (hb : x < B)
    (f : Fit (reg i + E.lit 1) := by decide) (fi : Fit (.lit i) := by decide) :
    Runs B I (inc i) m (write m i (x+1)) 1 :=
  ((register h).add (lit 1)).assign i hb f fi

theorem scanning {w N i : ℕ} {c : Cmd} (R : ℕ → Mem → Prop)
    (bound : ∀ j ≤ N, ∀ m, R j m → m i = j ∧ Term B I m b N)
    (hB : N ≤ B)
    (body : ∀ j < N, ∀ m, R j m → ∃ n, Runs B I c m n w ∧ n i = j ∧ R (j+1) (write n i (j+1)))
    (init : R 0 (write m i 0))
    (fi : Fit (.lit i) := by decide) (fr : Fit (reg i) := by decide)
    (fb : Fit b := by decide) (fs : Fit (reg i + E.lit 1) := by decide) :
    ∃ n, Runs B I (scan i b c) m n (1+(N*(w+1+1)+1)) ∧ R N n := by
  have ht (j : ℕ) (hj : j ≤ N) (u : Mem) (hu : R j u) :
      E.safe B I u (reg i) ∧ E.safe B I u b ∧
        (E.val I u (reg i) < E.val I u b ↔ j < N) := by
    obtain ⟨he,hv⟩ := bound j hj u hu
    exact ⟨trivial,hv.1,by rw [hv.2];change u i < N ↔ _;rw [he]⟩
  have hg (j : ℕ) (hj : j < N) (u : Mem) (hu : R j u) :
      ∃ v, Runs B I (c ▷ inc i) u v (w+1) ∧ R (j+1) v := by
    obtain ⟨v,hv,he,hr⟩ := body _ hj _ hu
    exact ⟨_,hv.seq (bump he (hj.trans_le hB) fs fi),hr⟩
  obtain ⟨v,hv,hr⟩ := Runs.iterate _ _ R ht hg init fr fb
  exact ⟨v,((lit 0).assign i (Nat.zero_le B) (by decide) fi).seq hv,hr⟩

end DSA.RAM.Exact
