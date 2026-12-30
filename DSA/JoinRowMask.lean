/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinOddOrder

@[expose] public section

/-!
# Binary row masks

Pair successive unit positions. A nonempty row costs two units,
which is exactly its number of active positions plus one when the
two statuses disagree. Prepending a whole row of identical bits
does not change this discrepancy.
-/

namespace DSA.Join.Matchings
open Finset

def rows : List Bool → Finset ℕ
  | [] => ∅
  | [a] => if a then {0} else ∅
  | a::b::s => if a || b then insert 0 ((rows s).image Nat.succ) else (rows s).image Nat.succ

def waste : List Bool → ℕ
  | [] => 0
  | [a] => diff a false
  | a::b::s => diff a b + waste s

theorem rows_card (s : List Bool) :
    2*(rows s).card = s.count true + waste s := by
  match s with
  | [] => simp [rows,waste]
  | [a] => cases a <;> simp [rows,waste,diff]
  | a::b::s =>
    have hh := rows_card s
    have hc : ((rows s).image Nat.succ).card = (rows s).card :=
      card_image_of_injective _ Nat.succ_injective
    have h₀ : 0 ∉ (rows s).image Nat.succ := by simp
    cases a <;> cases b <;>
      simp only [rows,waste,List.count_cons,Bool.or_false,Bool.or_true,
        Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,card_insert_of_notMem h₀,hc,diff] <;>
      simp <;> omega

theorem here {s : List Bool} {i : ℕ} (h : s[i]? = some true) : i/2 ∈ rows s := by
  match s with
  | [] => simp at h
  | [a] =>
    cases i with
    | zero => simp at h; simp [rows,h]
    | succ i => simp at h
  | a::b::s =>
    rcases i with _|_|i
    · simp at h
      simp [rows,h]
    · simp at h; simp [rows,h]
    ·
        have hg := here (s := s) (i := i) (by simpa using h)
        have hm : (i+2)/2 ∈ (rows s).image Nat.succ := mem_image.mpr ⟨_,hg,by omega⟩
        rw [rows]
        split
        · exact mem_insert_of_mem hm
        · exact hm

theorem row_clear {s : List Bool} {x h k : ℕ} (hp : 0 < h)
    (ht : ∀ i, x ≤ i → i < x+h → s[i]? = some true) (hk : k ∉ rows s) :
    2*k+2 ≤ x ∨ x+h ≤ 2*k := by
  by_contra! hn
  have ha := here (ht (max x (2*k)) (le_max_left _ _) (by omega))
  apply hk
  rwa [show max x (2*k)/2 = k by omega] at ha

theorem repeat_even (n : ℕ) (a : Bool) (s : List Bool) :
    waste (List.replicate (2*n) a ++ s) = waste s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    simp [waste,diff,ih]

theorem repeat_odd (n : ℕ) (a : Bool) (s : List Bool) :
    waste (List.replicate (2*n+1) a ++ s) = waste (a::s) := by
  rw [List.replicate_add,List.append_assoc,repeat_even]
  simp

end DSA.Join.Matchings
