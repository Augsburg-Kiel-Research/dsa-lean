/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.PrefixBuild
public import DSA.Hardness.Embed
public import DSA.Hardness.SpliceLoad

@[expose] public section

/-!
# The middle of the grid construction

Every root starts in slot zero, with the same height and the same color.
Each ordinary division refines all the current terminal requests. Splicing
the tests on the right keeps precisely the final blue requests in place.
-/

namespace DSA.Hardness.Grid

variable {J I : Type} (R : Type) [Fintype R] {b : ℕ}

def init (hb : 0 < b) : Prefix.Built where
  J := R
  finite := inferInstance
  P := {
    T := 0
    start _ := 0
    stop _ := 1
    height _ := 7*b
    red _ := true
    valid _ := by decide
    pos _ := by omega
    endBy _ := by decide
  }
  y _ := 0

def build : (d b : ℕ) → 0 < b → Prefix.Built
  | 0, _, hb => init R hb
  | d+1, b, hb => Prefix.grow (build d (3*b) (by omega)) hb

def middle (d b : ℕ) (hb : 0 < b) (S : Prefix I) :=
  (build R d b hb).P.splice S

abbrev First (P : Prefix J) := { j : J // P.start j = 0 }

theorem grow_late (P : Prefix J) (hb : 0 < b) (v : P.Last × Prefix.Piece) :
    (P.extend hb).start (.inr v) ≠ 0 := by
  change P.base v.1.val + Prefix.arrival v.2 ≠ 0
  have := (Prefix.piece_times v.2).1
  omega

def firstGrow (P : Prefix J) (hb : 0 < b) : First P ≃ First (P.extend hb) where
  toFun j := ⟨.inl j.val, j.property⟩
  invFun
    | ⟨.inl j,h⟩ => ⟨j,h⟩
    | ⟨.inr v,h⟩ => (grow_late P hb v h).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j | v,h⟩
    · rfl
    · exact (grow_late P hb v h).elim

theorem splice_late (P : Prefix J) (S : Prefix I) (i : I) :
    (P.splice S).start (.inr i) ≠ 0 := by
  change P.T+1+S.start i ≠ 0
  omega

def firstSplice (P : Prefix J) (S : Prefix I) : First P ≃ First (P.splice S) where
  toFun j := ⟨.inl j.val,j.property⟩
  invFun
    | ⟨.inl j,h⟩ => ⟨j,h⟩
    | ⟨.inr i,h⟩ => (splice_late P S i h).elim
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j | i,h⟩
    · rfl
    · exact (splice_late P S i h).elim

def parent : (d : ℕ) → {b : ℕ} → (hb : 0 < b) → R ≃ First (build R d b hb).P
  | 0, _, _ => ⟨fun r => ⟨r,rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  | d+1, b, hb => (parent d (b := 3*b) (by omega)).trans (firstGrow _ hb)

theorem parent_step (d : ℕ) (hb : 0 < b) (r : R) :
    (parent R (d+1) hb r).val = Sum.inl (β := (build R d (3*b) (by omega)).P.Last ×
      Prefix.Piece) (parent R d (b := 3*b) (by omega) r).val := rfl

theorem parent_height (d : ℕ) (hb : 0 < b) (r : R) :
    (build R d b hb).P.height (parent R d hb r).val = 7*b*3^d := by
  induction d generalizing b with
  | zero => simp [build, parent, init]
  | succ d ih =>
    rw [show 7*b*3^(d+1) = 7*(3*b)*3^d by rw [pow_succ]; ring]
    exact ih (b := 3*b) (by omega)

theorem parent_red (d : ℕ) (hb : 0 < b) (r : R) :
    (build R d b hb).P.red (parent R d hb r).val = true := by
  induction d generalizing b with
  | zero => rfl
  | succ d ih => exact ih (b := 3*b) (by omega)

def middleParent (d : ℕ) (hb : 0 < b) (S : Prefix I) :
    R ≃ First (middle R d b hb S) :=
  (parent R d hb).trans (firstSplice _ S)

theorem middleParent_height (d : ℕ) (hb : 0 < b) (S : Prefix I) (r : R) :
    (middle R d b hb S).height (middleParent R d hb S r).val = 7*b*3^d :=
  parent_height R d hb r

end DSA.Hardness.Grid
