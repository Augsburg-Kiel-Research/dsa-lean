/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.GroupDecide

@[expose] public section

namespace DSA.RAM.Grouping
open Exact Exact.Term
open scoped DSA.RAM.Block

variable {ι : Type} {X : Instance ι} {τ z : ℚ} {t : Table ι} {m n : Mem}
    {s B i j k l a d : ℕ} {I : Words}
 {v : Mem} {M x y w c : ℕ} {probe : Cmd} {tag : ι ↪ ℕ} {u : ι} {xs : List ι} {α β p q : ℚ}

/-- With r levels still to process, reserve r factors of two in
the scaled time coordinates. Cuts at events preserve every factor. -/
def Grid (w r : ℕ) (α : ℚ) := ∃ x : ℕ, Code w α (2^r*x)

theorem Grid.integer (i r : ℕ) : Grid (2^r) r (i:ℚ) :=
  ⟨i,by simp [Code]⟩

theorem Grid.weaken (h : Grid w j α) (hi : i ≤ j) : Grid w i α := by
  obtain ⟨a,ha⟩ := h
  exact ⟨2^(j-i)*a,by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi];exact ha⟩

theorem Grid.midpoint (l : Grid w (i+1) α) (r : Grid w (i+1) β) :
    Grid w i ((α+β)/2) := by
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := r
  refine ⟨a+b,?_⟩
  unfold Code at *
  rw [← mul_div_assoc,mul_add,ha,hb]
  push_cast
  ring

theorem Grid.average (l : Grid w (i+1) α) (r : Grid w (i+1) β)
    (hl : Code w α x) (hr : Code w β y) :
    Code w ((α+β)/2) ((x+y)/2) := by
  obtain ⟨j,hj⟩ := l.midpoint r
  have he : x+y = 2*(2^i*j) := by
    apply (Nat.cast_injective (R := ℚ))
    unfold Code at hl hr hj
    rw [Nat.cast_add,Nat.cast_mul,← hl,← hr,← hj]
    norm_num
    ring
  rw [he,Nat.mul_div_cancel_left _ (by decide)]
  exact hj

def meanTime := set (.lit 38) ((reg 30 + reg 31)/E.lit 2)

theorem mean_spec (I : Words) (h : Changes X tag α xs s w B m)
    (hl : Grid w (i+1) α) (hr : Grid w (i+1) β) (hb : Code w β (m 31))
    (hma : m 30 ≤ B) (hmb : m 31 ≤ B) (hw : Writes 35 40 m n) :
    ∃ v, Runs B I meanTime n v 1 ∧ Writes 35 40 m v ∧ Code w ((α+β)/2) (v 38) := by
  have u := ((register (B := B) (I := I) (hw 30 (by omega))).add
    (register (hw 31 (by omega)))).div (lit 2) (by decide)
  have he := u.assign 38 (by omega)
  refine ⟨_,he,hw.set _ (by decide) (by decide),?_⟩
  rw [write_eq]
  exact hl.average hr h.low hb

end DSA.RAM.Grouping
