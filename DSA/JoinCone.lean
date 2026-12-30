/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinZigzag
public import DSA.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Sign balancing by consistent labels

For a partial word the cone consists of linear combinations that are
strictly positive on every completion. It grows as the word is filled
in. If a matrix admits no balanced word with enough runs, each face
with a sufficiently long zigzag has a nonempty cone.
-/

namespace DSA.Join.Tucker
open Finset
open scoped Classical

variable {m n : ℕ} {S T : Face}

def flipBits (b : ℕ → Bool) (i : ℕ) := !(b i)

theorem extendsBits.flip {b : ℕ → Bool} (h : extendsBits S b) :
    extendsBits (rev S) (flipBits b) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  simp [flipBits,opp,h _ hy]

def upper (S : Face) (i : ℕ) : Bool := decide ((i,false) ∉ S)

theorem extends_upper (h : Valid S) : extendsBits S (upper S) := by
  rintro ⟨i,_|_⟩ hi
  · simp [upper,hi]
  · have hn := h _ hi
    simp [opp] at hn
    simp [upper,hn]

def weight (b : Bool) : ℝ := if b then 1 else -1

theorem weight_le (h : Valid S) {b : ℕ → Bool} (hb : extendsBits S b) (i : ℕ) :
    weight (b i) ≤ weight (upper S i) := by
  by_cases hi : (i,false) ∈ S
  · rw [hb _ hi,extends_upper h _ hi]
  · cases e : b i <;> simp [upper,weight,hi]

abbrev Rows (m : ℕ) := Fin m → ℕ → ℝ
abbrev Coeff (m : ℕ) := Fin m → ℝ

variable {w : Rows m} {a c : Coeff m}

def value (w : Rows m) (a : Coeff m) (j : ℕ) := ∑ i, a i * w i j

def dot (n : ℕ) (w : Rows m) (b : ℕ → Bool) (a : Coeff m) :=
  ∑ j ∈ range n, weight (b j) * value w a j

def Cone (n : ℕ) (w : Rows m) (S : Face) (a : Coeff m) :=
  ∀ b, extendsBits S b → 0 < dot n w b a

theorem dot_flip (b : ℕ → Bool) : dot n w (flipBits b) a = -dot n w b a := by
  have he (j) : weight (flipBits b j) = -weight (b j) := by
    cases h : b j <;> simp [weight,flipBits,h]
  simp [dot,he,sum_neg_distrib]

theorem dot_neg (b : ℕ → Bool) : dot n w b (-a) = -dot n w b a := by
  simp [dot,value,sum_neg_distrib]

theorem dot_add (b : ℕ → Bool) (r s : ℝ) :
    dot n w b (fun i => r*a i + s*c i) = r*dot n w b a + s*dot n w b c := by
  unfold dot
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold value
  simp only [add_mul,sum_add_distrib,mul_add,mul_sum]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl (fun i _ => by ring)
  · exact sum_congr rfl (fun i _ => by ring)

theorem Cone.reverse (h : Cone n w S a) : Cone n w (rev S) (-a) := by
  intro b hb
  have hf := hb.flip
  rw [rev_rev] at hf
  rw [dot_neg,← dot_flip]
  exact h _ hf

theorem Cone.mono (h : Cone n w S a) (ht : S ⊆ T) : Cone n w T a :=
  fun b hb => h b fun i hi => hb i (ht hi)

theorem Cone.combine (h : Cone n w S a) (h' : Cone n w S c) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) : Cone n w S (fun i => r*a i + s*c i) := by
  intro b hb
  rw [dot_add]
  exact add_pos (mul_pos hr (h b hb)) (mul_pos hs (h' b hb))

theorem Cone.nonzero (h : Cone n w S a) (hv : Valid S) : a ≠ 0 := by
  rintro rfl
  have := h _ (extends_upper hv)
  simp [dot,value] at this

def Solution (n : ℕ) (w : Rows m) :=
  ∃ b, n ≤ runs b n + m ∧ ∀ a, (∀ j < n, 0 ≤ value w a j) → 0 ≤ dot n w b a

theorem cone_of_failure (h : Legal n S) (hl : n ≤ longest n S + m) (hf : ¬Solution n w) :
    ∃ a, Cone n w S a := by
  have hb := extends_upper h.valid
  have he := runs_bound h hb
  have hg : ¬ ∀ a, (∀ j < n, 0 ≤ value w a j) → 0 ≤ dot n w (upper S) a :=
    fun ha => hf ⟨_,by omega,ha⟩
  push Not at hg
  obtain ⟨a,ha,hd⟩ := hg
  refine ⟨-a,fun b hb' => ?_⟩
  rw [dot_neg,neg_pos]
  exact lt_of_le_of_lt (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right
    (weight_le h.valid hb' j) (ha _ (mem_range.mp hj)))) hd

end DSA.Join.Tucker
