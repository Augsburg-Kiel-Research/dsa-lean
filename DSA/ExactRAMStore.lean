/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ExactRAMCompile

@[expose] public section

namespace DSA.RAM.Exact

open Block
open scoped DSA.RAM.Block

/-! A charge of one tick covers a pair of fixed expressions,
a data transfer or test, and the control edge following it.
The bound on expression complexity is verified on each use. -/

def limit := 1000000000
def tick (B : ℕ) := 8*limit*unit B

theorem limit_pos : 0 < limit := by decide
theorem tick_bound (B : ℕ) : 1 ≤ limit*unit B := Nat.mul_pos limit_pos (unit_pos B)

def Fit (e : E) := e.depth < 31 ∧ e.bill ≤ limit ∧ e.weight ≤ limit
instance (e : E) : Decidable (Fit e) := by unfold Fit; infer_instance

variable {B : ℕ} {I : Words} {m n o : Mem} {a b : E} {s : Store}

def pair (a b : E) := a.build 0 ▷ b.build 1

structure Ready (B : ℕ) (I : Words) (m : Mem) (a b : E) (s : Store) : Prop where
  has : Has s m
  left : s.reg (scratch 0) = a.val I m
  right : s.reg (scratch 1) = b.val I m
  left_bits : bits (a.val I m) ≤ limit*unit B
  right_bits : bits (b.val I m) ≤ limit*unit B

theorem prepare (hI : Valid B I) (hm : Small B m) (hs : Has s m)
    (ha : a.safe B I m) (hb : b.safe B I m) (fa : Fit a) (fb : Fit b) :
    ∃ t, Exec (encodeInput I) (pair a b) s t (2*(limit*unit B)) ∧
      t.out = s.out ∧ Ready B I m a b t := by
  obtain ⟨t,ht,hu,hl⟩ := E.compile a (d := 0) (by have := fa.1; omega) hI hm ha hs
  obtain ⟨v,hv,hw,hr⟩ :=
    E.compile b (d := 1) (by have := fb.1; omega) hI hm hb (hu.has hs)
  refine ⟨_,(ht.seq hv).weaken ?_,hw.out.trans hu.out,hw.has (hu.has hs),
    (hw.earlier 0 (by decide)).trans hl,hr,?_,?_⟩
  · rw [two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ fa.2.1) (Nat.mul_le_mul_right _ fb.2.1)
  · exact (word_charge (E.val_bound hI hm ha)).trans (Nat.mul_le_mul_right _ fa.2.2)
  · exact (word_charge (E.val_bound hI hm hb)).trans (Nat.mul_le_mul_right _ fb.2.2)

variable {c e : Cmd} {x y : ℕ}

def Runs (B : ℕ) (I : Words) (c : Cmd) (m n : Mem) (x : ℕ) :=
  Valid B I → Small B m → ∀ s, Has s m →
    ∃ t, Exec (encodeInput I) c s t (x*tick B) ∧ t.out = s.out ∧ Has t n ∧ Small B n

def set (a b : E) : Cmd := pair a b ▷ .atom (.storeInt (scratch 0) (scratch 1))
def write (m : Mem) (i j : ℕ) := Function.update m i j

theorem write_eq (m : Mem) (i j : ℕ) : write m i j i = j := Function.update_self ..
theorem write_ne {i k : ℕ} (h : k ≠ i) (m : Mem) (j : ℕ) : write m i j k = m k :=
  Function.update_of_ne h ..

namespace Runs

theorem weaken (h : Runs B I c m n x) (hxy : x ≤ y) : Runs B I c m n y := by
  intro hi hm s hs
  obtain ⟨t,ht,hg⟩ := h hi hm s hs
  exact ⟨t,ht.weaken (Nat.mul_le_mul_right _ hxy),hg⟩

theorem skip (B : ℕ) (I : Words) (m : Mem) : Runs B I .skip m m 0 :=
  fun _ hm s hs => ⟨s,by rw [zero_mul]; exact .skip _,rfl,hs,hm⟩

theorem seq (h : Runs B I c m n x) (g : Runs B I e n o y) :
    Runs B I (c ▷ e) m o (x+y) := by
  intro hi hm s hs
  obtain ⟨t,ht,ho,hv,hn⟩ := h hi hm s hs
  obtain ⟨u,hu,hp,hg⟩ := g hi hn t hv
  rw [add_mul]
  exact ⟨u,ht.seq hu,hp.trans ho,hg⟩

theorem save {i j : ℕ} (ha : a.safe B I m) (hb : b.safe B I m)
    (hi : a.val I m = i) (hj : b.val I m = j) (hl : j ≤ B)
    (fa : Fit a := by decide) (fb : Fit b := by decide) :
    Runs B I (set a b) m (write m i j) 1 := by
  intro hI hm s hs
  subst i j
  obtain ⟨t,ht,ho,hv⟩ := prepare hI hm hs ha hb fa fb
  have hh := Exec.store (encodeInput I) t (scratch 0) (scratch 1) _ hv.left
  rw [hv.right] at hh
  refine ⟨_,(ht.seq hh).weaken ?_,ho,?_,?_⟩
  · have := tick_bound B
    have := hv.left_bits
    have := hv.right_bits
    rw [one_mul,tick,mul_assoc]
    omega
  · intro j
    by_cases h : j = a.val I m
    · simp [Frame.write,write,h]
    · simpa [Frame.write,write,h] using hv.has j
  · intro j
    by_cases h : j = a.val I m
    · simpa [write,h]
    · simpa [write,h] using hm j

end Runs

end DSA.RAM.Exact
