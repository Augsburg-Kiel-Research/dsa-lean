/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupScan

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd}

/-- All locations outside a closed interval are preserved. -/
def Writes (i j : ℕ) (m n : Mem) := ∀ p : ℕ, (p < i ∨ j < p) → n p = m p

theorem Writes.refl (m : Mem) (i j : ℕ) : Writes i j m m := fun _ _ => rfl

theorem Writes.trans (h : Writes i j m n) (h' : Writes i j n v) :
    Writes i j m v := fun p hp => (h' p hp).trans (h p hp)

theorem Writes.widen (h : Writes i j m n) (ha : k ≤ i) (hb : j ≤ l) :
    Writes k l m n := fun p hp => h p (by omega)

theorem Writes.set (h : Writes i j m n) (x : ℕ) (hl : i ≤ k) (hu : k ≤ j) :
    Writes i j m (write n k x) :=
  fun p hp => (write_ne (by omega : p ≠ k) ..).trans (h p hp)

/-- 35 holds the query, 36 the measured mass, 33 the threshold.
A measurement may also use cell 37 as scratch. -/
def Determines (B : ℕ) (I : Words) (m : Mem) (probe : Cmd) (M x c : ℕ) :=
  ∀ u, Writes 35 40 m u → u 35 ≤ M →
    ∃ v, Runs B I probe u v c ∧ Writes 36 37 u v ∧ (v 36 < v 33 ↔ u 35 < x)

def halve :=
  branch .less (reg 36) (reg 33) (set (.lit 38) (reg 35 + E.lit 1))
    (set (.lit 39) (reg 35))

structure Bracket (x M : ℕ) (m : Mem) : Prop where
  lower : m 38 ≤ x
  upper : x ≤ m 39
  max : m 39 ≤ M

theorem halve_spec (I : Words) (h : Bracket x M m)
    (ht : m 36 < m 33 ↔ m 35 < x)
    (hm : m 35 = (m 38 + m 39)/2) (hb : M ≤ B) :
    ∃ n, Runs B I halve m n 2 ∧ Writes 38 39 m n ∧
      Bracket x M n ∧ n 39 - n 38 ≤ (m 39 - m 38)/2 := by
  have hc := (register (B := B) (I := I) (rfl : m 36 = m 36)).lt
    (register (rfl : m 33 = m 33))
  obtain ⟨hl,hu,he⟩ := h
  have hi := register (B := B) (I := I) (rfl : m 35 = m 35)
  by_cases hk : m 36 < m 33
  · have := ht.mp hk
    have hr := hc.use (d := set (.lit 39) (reg 35)) hk ((hi.add (lit 1)).assign 38 (by omega))
    refine ⟨_,hr,(Writes.refl m 38 39).set _ (by decide) (by decide),?_⟩
    constructor
    · constructor <;> simp [write,Function.update] <;> omega
    · rw [write_ne (by decide : 39 ≠ 38),write_eq]
      omega
  · have := mt ht.mpr hk
    have hr := hc.miss (c := set (.lit 38) (reg 35 + E.lit 1)) hk (hi.assign 39 (by omega))
    refine ⟨_,hr,(Writes.refl m 38 39).set _ (by decide) (by decide),?_⟩
    constructor
    · constructor <;> simp [write,Function.update] <;> omega
    · rw [write_eq,write_ne (by decide : 38 ≠ 39)]
      omega

end DSA.RAM.Grouping
