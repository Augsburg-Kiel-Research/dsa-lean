/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveAssignment

/-!
# Measuring the reserve on address atoms

One transition and a partial assignment of atoms to physical cells suffice
to compute all the population, old-index and release entries of a sample.
An atom is counted only when its index is exactly one below the new
threshold. Hence every deposit to a live label freezes at this transition.
For a terminal label the old-index width itself can be used as an upper
bound on the useful part. No credit is needed for this label.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {D S : ℕ} {A X T : Type*}

namespace Status

/-- Pair of thresholds recorded by the old-index test. -/
def hit (a : Status D) (c : Action D) : Option (Fin D × Option (Fin D)) :=
  match a.point with
  | .frozen _ => none
  | .available u =>
    let v := a.next c
    if a.index.val + 1 = Option.elim v D Fin.val then some (u,v) else none

theorem hit_live {a : Status D} {c : Action D} {u v : Fin D}
    (h : a.hit c = some (u,some v)) :
    ¬ a.frozen ∧ (a.act c).frozen ∧ a.index.val + 1 = v.val := by
  have ha : ¬ a.frozen := by
    intro hf
    simp [hit, point_frozen hf] at h
  unfold hit at h
  split at h
  · contradiction
  · simp only at h
    split at h
    · rename_i he
      have eq := (Prod.mk.inj (Option.some.inj h)).2
      rw [eq] at he
      refine ⟨ha,(a.test c).mpr ?_,he⟩
      unfold next at eq
      split at eq
      · cases eq
        exact Nat.lt_of_succ_le (le_of_eq he)
      · contradiction
    · contradiction

end Status

/-- Slot demands and their geometric errors have one entry per label pair.
The deposit depends only on the child and the atom. -/
structure Measurement (A X T : Type*) (D : ℕ) where
  action : A → Status.Action D
  deposit : A → Option X
  demand : Fin D → Option (Fin D) → T → ℚ
  omitted : Fin D → Option (Fin D) → T → ℚ
  overhang : Fin D → Option (Fin D) → T → ℚ

namespace Measurement

variable (b : Measurement A X T D) (a : A → Status D) (mass : A → ℚ)

def after (r : A) := (a r).act (b.action r)

variable [DecidableEq X]

/-- Every deposit has at most one label pair. -/
def owner (x : X) (r : A) : Option (Fin D × Fin D) :=
  if b.deposit r = some x then
    match (a r).hit (b.action r) with
    | some (u,some v) => some (u,v)
    | _ => none
  else none

theorem owns (x : X) (r : A) (u v : Fin D) :
    b.owner a x r = some (u,v) ↔
      b.deposit r = some x ∧ (a r).hit (b.action r) = some (u,some v) := by
  unfold owner
  split
  · rename_i he
    cases (a r).hit (b.action r) with
    | none => simp
    | some p =>
      obtain ⟨i,j⟩ := p
      cases j <;> simp [he]
  · rename_i he
    simp [he]

variable [Fintype A]

def sample : Sample ℚ X T D where
  exposure u v := ∑ r,
    if (a r).point = .available u ∧ (a r).next (b.action r) = v then mass r else 0
  surviving u v := ∑ r,
    if (a r).point = .available u ∧ (b.after a r).point = .available v then mass r else 0
  passing u v q := ∑ r,
    Point.passes (mass r) q (a r).point (a r).index ((a r).next (b.action r)) u v
  oldIndex u v _ := ∑ r, if (a r).hit (b.action r) = some (u,v) then mass r else 0
  charged := b.demand
  useful u v _ := ∑ r,
    if (a r).hit (b.action r) = some (u,v) ∧ (v = none ∨ (b.deposit r).isSome)
    then mass r else 0
  omitted := b.omitted
  overhang := b.overhang
  freed u v x := ∑ r, if b.owner a x r = some (u,v) then mass r else 0

theorem observed : Observed mass a b.action (b.sample a mass) where
  exposure _ _ := rfl
  survivors _ _ := rfl
  passing _ _ _ := rfl

theorem useful_bound (hw : ∀ r, 0 ≤ mass r) (u : Fin D) (v : Option (Fin D)) (t : T) :
    (b.sample a mass).useful u v t ≤ (b.sample a mass).oldIndex u v t := by
  apply sum_le_sum
  intro r _
  split
  · rename_i h
    rw [ite_eq_left h.1]
  · split <;> first | exact hw r | exact le_rfl

theorem released [Fintype X] (u v : Fin D) (t : T) :
    (b.sample a mass).useful u (some v) t = ∑ x, (b.sample a mass).freed u v x := by
  simp only [sample, b.owns]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  cases b.deposit r <;> simp [ite_and]

def credit {free : X → A → Bool} (hf : ∀ r x, b.deposit r = some x → free x r)
    (x : X) : Release.Credit mass (free x) x a b.action (b.sample a mass) where
  owner := b.owner a x
  allowed r u v h := hf r x ((b.owns a x r u v).mp h).1
  old r u v h := (Status.hit_live ((b.owns a x r u v).mp h).2).1
  new r u v h := (Status.hit_live ((b.owns a x r u v).mp h).2).2.1
  mass _ _ := rfl

/-- Remaining geometric checks for a transition. A deposit uses a free atom
of the cell at the old index. The parent grid of candidate i has index i,
so its own cell has index i+1. -/
structure Geometry (S : ℕ) (index : X → ℕ) (free : X → A → Bool) : Prop where
  free_atom : ∀ r x, b.deposit r = some x → free x r
  grid : ∀ r x, b.deposit r = some x → index x = (a r).index.val + 1
  demand_nn : ∀ u v t, 0 ≤ b.demand u v t
  parts : ∀ u v t, b.demand u v t ≤
    (b.sample a mass).useful u v t + b.omitted u v t + b.overhang u v t
  omitted : ∀ u v t, b.omitted u v t ≤ Scales.error S
  overhang : ∀ u v t, b.overhang u v t ≤ Scales.error S

variable {b a mass} {index : X → ℕ} {free : X → A → Bool}

theorem Geometry.charges [Fintype X] (h : b.Geometry a mass S index free)
    (hw : ∀ r, 0 ≤ mass r) :
    Charges (Scales.allowed S index) (b.sample a mass) (Scales.error S) where
  nonneg := h.demand_nn
  parts := h.parts
  index := b.useful_bound a mass hw
  omitted := h.omitted
  overhang := h.overhang
  freed_nn u v x := by
    apply sum_nonneg
    intro r _
    split <;> first | exact hw r | exact le_rfl
  support u v x hx := by
    apply sum_eq_zero
    intro r _
    split
    · rename_i ho
      obtain ⟨hd,hh⟩ := (b.owns a x r u v).mp ho
      have he := (h.grid r x hd).trans (Status.hit_live hh).2.2
      exact False.elim (hx (le_of_eq (congrArg (Scales.w S) he.symm)))
    · rfl
  freed u v t := (b.released a mass u v t).le

end Measurement

end DSA.Reserve
