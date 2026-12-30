/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplit

@[expose] public section

/-!
# A binary tree of rational lifetimes

The root is [-32,0). Two order reversing affine maps send its
endpoints to the two child intervals. Descendants cluster near
their parent's designated endpoint. We record all crossing,
containment and disjointness properties needed for the row bound.
-/

namespace DSA.Join.Binary

abbrev Word := List Bool

structure Interval where
  l : ℚ
  r : ℚ
  lt : l < r

namespace Interval

def cross (I J : Interval) :=
  (I.l < J.l ∧ J.l < I.r ∧ I.r < J.r) ∨ (J.l < I.l ∧ I.l < J.r ∧ J.r < I.r)

def inside (I J : Interval) := J.l < I.l ∧ I.r < J.r

def apart (I J : Interval) := I.r < J.l ∨ J.r < I.l

def active (I : Interval) (t : ℚ) := I.l ≤ t ∧ t < I.r

def scale : Bool → ℚ
  | false => 1
  | true => 4

def reflect (b : Bool) (x : ℚ) := -scale b - scale b/16*x

theorem rev_lt (b : Bool) {x y : ℚ} : reflect b x < reflect b y ↔ y < x := by
  cases b <;> simp only [reflect,scale] <;> constructor <;> intro h <;> linarith

def child (b : Bool) (I : Interval) : Interval :=
  ⟨reflect b I.r,reflect b I.l,(rev_lt b).mpr I.lt⟩

variable {I J : Interval}

theorem cross_rev (I J : Interval) : I.cross J ↔ J.cross I := or_comm
theorem apart_rev (I J : Interval) : I.apart J ↔ J.apart I := or_comm

theorem rev_inj (b : Bool) {x y : ℚ} (h : reflect b x = reflect b y) : x = y := by
  cases b <;> simp only [reflect,scale] at h <;> linarith

theorem child_inj {b : Bool} (h : child b I = child b J) : I = J := by
  have he := rev_inj b (show reflect b I.r = reflect b J.r from congrArg Interval.l h)
  have hf := rev_inj b (show reflect b I.l = reflect b J.l from congrArg Interval.r h)
  cases I
  cases J
  simp_all

theorem child_cross (b : Bool) (I J : Interval) :
    (child b I).cross (child b J) ↔ I.cross J := by
  simp only [cross,child,rev_lt]
  tauto

theorem child_inside (b : Bool) (I J : Interval) :
    (child b I).inside (child b J) ↔ I.inside J := by
  simp only [inside,child,rev_lt]
  exact and_comm

theorem child_apart (b : Bool) (I J : Interval) :
    (child b I).apart (child b J) ↔ I.apart J := by
  simp only [apart,child,rev_lt]
  exact or_comm

theorem inside.not_cross (h : I.inside J) : ¬I.cross J := by
  rintro (h'|h')
  · exact h.1.not_gt h'.1
  · exact h.2.not_gt h'.2.2

theorem inside.ne (h : I.inside J) : I ≠ J := by rintro rfl; exact lt_irrefl _ h.1

theorem apart.not_cross (h : I.apart J) : ¬I.cross J := by
  have := I.lt
  have := J.lt
  unfold apart at h
  rintro (h'|h') <;> rcases h with h|h <;> linarith

theorem apart.ne (h : I.apart J) : I ≠ J := by
  rintro rfl
  rcases h with h|h <;> exact I.lt.not_gt h

theorem apart.not_both (h : I.apart J) {t : ℚ} (hi : I.active t) (hj : J.active t) : False := by
  rcases h with h|h <;> unfold active at * <;> linarith

end Interval

open DSA.Join.Binary.Interval

def span : Word → Interval
  | [] => ⟨-32,0,by norm_num⟩
  | b::w => child b (span w)

theorem small (b : Bool) (w : Word) :
    -6 ≤ (span (b::w)).l ∧ (span (b::w)).r ≤ 6 := by
  induction w generalizing b with
  | nil => cases b <;> norm_num [span,child,reflect,scale]
  | cons c w ih =>
    have hh := ih c
    have := (span (c::w)).lt
    rw [span]
    cases b <;> simp only [child,reflect,scale] <;> constructor <;> linarith

theorem wide_child (c : Bool) (w : Word) :
    -6 ≤ (span (true::c::w)).l ∧ (span (true::c::w)).r < -2 := by
  have hh := small c w
  rw [span]
  simp only [child,reflect,scale]
  constructor <;> linarith

theorem narrow_child (c : Bool) (w : Word) :
    -2 < (span (false::c::w)).l ∧ (span (false::c::w)).r < 0 := by
  have hh := small c w
  rw [span]
  simp only [child,reflect,scale]
  constructor <;> linarith

theorem root_grand (b c : Bool) (w : Word) : (span (b::c::w)).inside (span []) := by
  cases b
  · have := narrow_child c w
    change -32 < _ ∧ _ < 0
    constructor <;> linarith
  · have := wide_child c w
    change -32 < _ ∧ _ < 0
    constructor <;> linarith

theorem siblings (u v : Word) : (span (false::u)).inside (span (true::v)) ∨
    (span (false::u)).apart (span (true::v)) := by
  have hl : -2 < (span (false::u)).l ∧ (span (false::u)).r < 2 := by
    cases u with
    | nil => norm_num [span,child,reflect,scale]
    | cons c w => have := narrow_child c w; constructor <;> linarith
  cases v with
  | nil =>
    left
    have he : (span [true]).l = -4 ∧ (span [true]).r = 4 := by norm_num [span,child,reflect,scale]
    unfold inside
    constructor <;> linarith
  | cons c w => exact Or.inr (Or.inr ((wide_child c w).2.trans hl.1))

theorem cousins (b c d e : Bool) (u v : Word) (hn : b ≠ c) :
    (span (b::d::u)).apart (span (c::e::v)) := by
  cases b <;> cases c <;> try contradiction
  · exact Or.inr ((wide_child e v).2.trans (narrow_child d u).1)
  · exact Or.inl ((wide_child d u).2.trans (narrow_child e v).1)

end DSA.Join.Binary
