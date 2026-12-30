/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinBinary

@[expose] public section

/-!
# Exact crossing graph and independent tracks

A crossing is precisely deletion or insertion of the last bit.
Track zero is reserved for the root and each positive depth has
two other tracks, one for each child index.
-/

namespace DSA.Join.Binary
open DSA.Join.Binary.Interval

theorem sibling_ne (u v : Word) : span (false::u) ≠ span (true::v) := by
  rcases siblings u v with h|h <;> exact h.ne

theorem sibling_non_cross (u v : Word) : ¬(span (false::u)).cross (span (true::v)) := by
  rcases siblings u v with h|h <;> exact h.not_cross

theorem root_ne (b : Bool) (w : Word) : span [] ≠ span (b::w) := by
  intro he
  have hh := (small b w).1
  rw [← he] at hh
  norm_num [span] at hh

theorem injective : Function.Injective span := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v => exact False.elim (root_ne b v hv)
  | cons b u ih =>
    intro v hv
    cases v with
    | nil => exact False.elim (root_ne b u hv.symm)
    | cons c v =>
      have he : b = c := by
        cases b <;> cases c <;> try rfl
        · exact False.elim (sibling_ne u v hv)
        · exact False.elim (sibling_ne v u hv.symm)
      subst c
      exact congrArg (b :: ·) (ih (child_inj (b := b) hv))

theorem root_cross (w : Word) : (span []).cross (span w) ↔ ∃ b, w = [b] := by
  rcases w with _|⟨b,_|⟨c,w⟩⟩
  · simp [cross]
  · cases b <;> norm_num [span,child,reflect,scale,cross]
  · have hn := (root_grand b c w).not_cross
    rw [cross_rev]
    simp [hn]

def edge (u v : Word) := (∃ b, u = v ++ [b]) ∨ (∃ b, v = u ++ [b])

theorem crossing (u v : Word) : (span u).cross (span v) ↔ edge u v := by
  induction u generalizing v with
  | nil => simp [root_cross,edge]
  | cons b u ih =>
    cases v with
    | nil =>
      rw [cross_rev,root_cross]
      simp [edge]
    | cons c v =>
      by_cases he : b = c
      · subst c
        rw [span,span,child_cross,ih]
        simp [edge]
      · have hn : ¬(span (b::u)).cross (span (c::v)) := by
          cases b <;> cases c <;> try contradiction
          · exact sibling_non_cross _ _
          · rw [cross_rev]; exact sibling_non_cross _ _
        simp [hn,edge,he,Ne.symm he]

theorem within (u v : Word) (hl : 2 ≤ v.length) : (span (u++v)).inside (span u) := by
  induction u with
  | nil =>
    rcases v with _|⟨b,_|⟨c,v⟩⟩
    · simp at hl
    · simp at hl
    · exact root_grand b c v
  | cons b u ih =>
    rw [List.cons_append,span,span,child_inside]
    exact ih

def track : Word → ℕ
  | [] => 0
  | [b] => if b then 2 else 1
  | _::c::w => 2 + track (c::w)

theorem track_bound (u : Word) : track u ≤ 2*u.length := by
  induction u with
  | nil => simp [track]
  | cons b w ih =>
    cases w <;> simp only [track,List.length_cons,List.length_nil] at *
    · split <;> omega
    · omega

theorem track_pos (b : Bool) (w : Word) : 0 < track (b::w) := by
  cases w <;> simp [track]
  split <;> decide

theorem track_big (b c : Bool) (w : Word) : 2 < track (b::c::w) := by
  rw [track]
  have := track_pos c w
  omega

theorem tracks (u v : Word) (hn : u ≠ v) (he : track u = track v) :
    (span u).apart (span v) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => contradiction
    | cons c w => exact False.elim ((track_pos c w).ne he)
  | cons b u ih =>
    cases v with
    | nil => exact False.elim ((track_pos b u).ne he.symm)
    | cons c v =>
      by_cases h : b = c
      · subst c
        rw [span,span,child_apart]
        apply ih _ (by intro h; exact hn (by rw [h]))
        rcases u with _|⟨d,u⟩ <;> rcases v with _|⟨e,v⟩
        · rfl
        · have := track_big b e v
          rw [← he,track] at this
          split at this <;> omega
        · have := track_big b d u
          rw [he,track] at this
          split at this <;> omega
        · rw [track,track] at he
          omega
      · rcases u with _|⟨d,u⟩ <;> rcases v with _|⟨e,v⟩
        · cases b <;> cases c <;> simp [track] at *
        · have := track_big c e v
          rw [← he,track] at this
          split at this <;> omega
        · have := track_big b d u
          rw [he,track] at this
          split at this <;> omega
        · exact cousins _ _ _ _ _ _ h

end DSA.Join.Binary
