/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.NearSearch

@[expose] public section

/-!
# Shared-unit output for binary rational data

The output consists of a signed exponent and a list of natural numbers.
The list is in input order. The zero-length case needs no integer search.
-/
namespace DSA.Near
open Machine Box.Sharp

def allocate (p : Data) : ℤ × List ℕ :=
  if p.2.isEmpty then (0,[]) else
  let d := Rounding.accuracy p.1
  (exponent (tallest p.2) p.2.length d,bottoms (read p.2.length p.2) d)

def trials (p : Data) : ℕ :=
  if p.2.isEmpty then 0 else
  countRows (reduced (read p.2.length p.2) (Rounding.accuracy p.1))

theorem shared_unit {n : ℕ} (X : Instance (Fin n)) (ε : ℚ) (he : 0 < ε) (h1 : ε ≤ 1) :
    let d := Rounding.accuracy ε
    let p := (ε,rows X)
    trials p ≤ 2 ^ factor searchConstant d * n ∧
      ∃ (e : ℤ) (b : Fin n → ℕ) (H : ℝ),
        allocate p = (e,List.ofFn b) ∧ (∀ i, b i ≤ 64*n^2*d) ∧
        X.Approx (1+ε) (fun i => (2:ℝ)^e * b i) H := by
  dsimp only
  by_cases hn : n = 0
  · subst n
    refine ⟨Nat.zero_le _,0,fun _ => 0,0,rfl,fun i => Fin.elim0 i,
      ⟨le_rfl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
    rintro H ⟨y,h⟩
    exact mul_nonneg (by positivity) h.nonneg
  let : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  have hh : (rows X).length = n := by simp [rows]
  have hne : (rows X).isEmpty = false := by
    cases e : rows X with
    | nil => rw [e,List.length_nil] at hh; exact (hn hh.symm).elim
    | cons => rfl
  have hd : 1/ε ≤ (Rounding.accuracy ε:ℚ) := Nat.le_ceil _
  obtain ⟨b,H,hb,hi,ha⟩ := dyadic_solution (X := X) he h1 hd
  refine ⟨?_,exponent (tallest (rows X)) n (Rounding.accuracy ε),b,H,?_,hi,?_⟩
  · simp only [trials,hne,Bool.false_eq_true,↓reduceIte]
    rw [hh,read_rows]
    exact (search (X := X) he h1 hd).1
  · simp only [allocate,hne,Bool.false_eq_true,↓reduceIte]
    rw [hh,read_rows,hb]
  · simpa only [step,dyadic,Rat.cast_zpow,Rat.cast_ofNat] using ha

end DSA.Near
