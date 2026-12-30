/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.ArityTimeExtend
public import DSA.Hardness.ArityTimeCount

@[expose] public section

/-!
# Recursive grid middle with odd arity

The unit of the previous round is multiplied by the arity. The tree
can be placed at any separated family of root addresses.
-/

namespace DSA.Hardness.Arity
open Finset Spacing

variable {J I : Type} (R : Type) [Fintype R] {b H : ℕ}

def grow (U : Prefix.Built) (r : ℕ) (hb : 0 < b) : Prefix.Built where
  J := Next U.P r
  finite := inferInstance
  P := extend U.P r hb
  y := home U.P r b U.y

def build (r : ℕ) (hr : 7 ≤ r ∧ r%2=1) : (t b : ℕ) → 0 < b → Prefix.Built
  | 0, b, hb => Grid.plain R (show 0 < 21*b by omega)
  | t+1, b, hb => grow (build r hr t (r*b) (Nat.mul_pos (by omega) hb)) r hb

def middle (r : ℕ) (hr : 7 ≤ r ∧ r%2=1) (t b : ℕ) (hb : 0 < b) (S : Prefix I) :=
  (build R r hr t b hb).P.splice S

theorem grow_late (P : Prefix J) (r : ℕ) (hb : 0 < b) (v : P.Last × Piece r) :
    (extend P r hb).start (.inr v) ≠ 0 := by
  change base P r (P.red v.1.val) + arrival v.2 ≠ 0
  have := (times v.2).1
  omega

def firstGrow (P : Prefix J) (r : ℕ) (hb : 0 < b) : Grid.First P ≃ Grid.First (extend P r hb) where
  toFun j := ⟨.inl j.val, j.property⟩
  invFun
    | ⟨.inl j,h⟩ => ⟨j,h⟩
    | ⟨.inr v,h⟩ => (grow_late P r hb v h).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j | v,h⟩
    · rfl
    · exact (grow_late P r hb v h).elim

variable (r : ℕ) (hr : 7 ≤ r ∧ r%2=1)

def parent : (t : ℕ) → {b : ℕ} → (hb : 0 < b) → R ≃ Grid.First (build R r hr t b hb).P
  | 0, _, _ => ⟨fun i => ⟨i,rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  | t+1, b, hb => (parent t (b := r*b) (Nat.mul_pos (by omega) hb)).trans (firstGrow _ r hb)

theorem parent_step (t : ℕ) (hb : 0 < b) (i : R) :
    (parent R r hr (t+1) hb i).val = Sum.inl
      (β := (build R r hr t (r*b) (Nat.mul_pos (by omega) hb)).P.Last × Piece r)
      (parent R r hr t (b := r*b) (Nat.mul_pos (by omega) hb) i).val := rfl

theorem parent_height (t : ℕ) (hb : 0 < b) (i : R) :
    (build R r hr t b hb).P.height (parent R r hr t hb i).val = 21*b*r^t := by
  induction t generalizing b with
  | zero => simp [build, parent, Grid.plain]
  | succ t ih =>
    rw [show 21*b*r^(t+1) = 21*(r*b)*r^t by rw [pow_succ]; ring]
    exact ih (b := r*b) (Nat.mul_pos (by omega) hb)

theorem parent_red (t : ℕ) (hb : 0 < b) (i : R) :
    (build R r hr t b hb).P.red (parent R r hr t hb i).val = true := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => exact ih (b := r*b) (Nat.mul_pos (by omega) hb)

def middleParent (t : ℕ) (hb : 0 < b) (S : Prefix I) :
    R ≃ Grid.First (middle R r hr t b hb S) :=
  (parent R r hr t hb).trans (Grid.firstSplice _ S)

theorem middleParent_height (t : ℕ) (hb : 0 < b) (S : Prefix I) (i : R) :
    (middle R r hr t b hb S).height (middleParent R r hr t hb S i).val = 21*b*r^t :=
  parent_height R r hr t hb i

theorem uniform (t : ℕ) (hb : 0 < b) : (build R r hr t b hb).P.Uniform (21*b) := by
  cases t with
  | zero => exact fun _ => rfl
  | succ t => exact next_uniform _ _ hb

end DSA.Hardness.Arity
