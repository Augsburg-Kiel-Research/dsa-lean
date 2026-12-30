/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.ReserveMotion

/-!
# Disjoint release of address atoms

Fix the slot and the destination cell. Reserve an atom of this cell only
if it is not occupied by a simultaneous home envelope. A useful part can
be credited only on the unique step at which its atoms freeze. This proves
the capacity bound by telescoping the available width inside the cell.
-/

@[expose] public section

namespace DSA.Reserve

open Finset

variable {K A X T : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {D : ℕ}

namespace Selection

variable [LinearOrder A] [Fintype A] {R : Row A} (B : Selection R K D)

theorem new_release {a : A → Status D} (h : (R.grid D).Coherent a)
    {i : Fin D} {s : Finset A} (hu : B.Used a i s)
    {x : A} (hx : x ∈ s) (ht : (a x).threshold ≤ i.val)
    (z : Fin (Draw.samples D)) :
    ¬ (a x).frozen ∧ (Grid.resample a B.mask z x).frozen ∧
      (Grid.resample a B.mask z x).index = i := by
  rw [B.freeze h hu hx ht z,Status.frozen,B.shared_status h hu hx ht]
  exact ⟨not_lt.mpr ht,Nat.lt_succ_self _,rfl⟩

end Selection

namespace Release

variable [Fintype A]

def remaining (w : A → K) (space : A → Bool) (a : A → Status D) : K :=
  ∑ r, if space r ∧ (a r).threshold ≤ (a r).index.val then w r else 0

/-- An atom credited by this step can be used by only one pair of labels.
The terminal label needs no credit. -/
structure Credit (w : A → K) (space : A → Bool) (x : X) (a : A → Status D)
    (c : A → Status.Action D) (b : Sample K X T D) where
  owner : A → Option (Fin D × Fin D)
  allowed : ∀ r u v, owner r = some (u,v) → space r
  old : ∀ r u v, owner r = some (u,v) → ¬ (a r).frozen
  new : ∀ r u v, owner r = some (u,v) → ((a r).act (c r)).frozen
  mass : ∀ u v, b.freed u v x = ∑ r, if owner r = some (u,v) then w r else 0

variable {w : A → K} {space : A → Bool} {x : X} {a a' : A → Status D}
  {c : A → Status.Action D} {b : Sample K X T D}

omit [IsStrictOrderedRing K] in
theorem Credit.local_bound (h : Credit w space x a c b) (hw : ∀ r, 0 ≤ w r) (r : A) :
    (∑ v, ∑ u, if h.owner r = some (u,v) then w r else 0) +
      (if space r ∧ ((a r).act (c r)).threshold ≤ ((a r).act (c r)).index.val then w r else 0)
    ≤ (if space r ∧ (a r).threshold ≤ (a r).index.val then w r else 0) := by
  cases ho : h.owner r with
  | none =>
    simp only [reduceCtorEq, ite_false, sum_const_zero, zero_add]
    split
    · rename_i hr
      have hold : (a r).threshold ≤ (a r).index.val :=
        le_of_not_gt fun hf => not_lt.mpr hr.2 ((a r).frozen_forever (c r) hf).1
      rw [ite_eq_left ⟨hr.1,hold⟩]
    · split <;> first | exact hw r | exact le_rfl
  | some p =>
    obtain ⟨i,j⟩ := p
    have hh := h.allowed r i j ho
    have hv : (a r).threshold ≤ (a r).index.val := le_of_not_gt (h.old r i j ho)
    have hn := not_le.mpr (show ((a r).act (c r)).index.val <
      ((a r).act (c r)).threshold from h.new r i j ho)
    simp [hh,hv,hn,ite_and]

theorem Credit.balance (h : Credit w space x a c b) (hw : ∀ r, 0 ≤ w r) :
    (∑ v, ∑ u, b.freed u v x) + remaining w space (fun r => (a r).act (c r)) ≤
      remaining w space a := by
  simp_rw [h.mass]
  rw [show (∑ v, ∑ u, ∑ r, if h.owner r = some (u,v) then w r else 0) =
      ∑ r, ∑ v, ∑ u, if h.owner r = some (u,v) then w r else 0 by
        rw [sum_comm (f := fun r v => ∑ u, if h.owner r = some (u,v) then w r else 0)]
        exact sum_congr rfl fun v _ => sum_comm]
  unfold remaining
  rw [← sum_add_distrib]
  exact sum_le_sum fun r _ => h.local_bound hw r

variable [Fintype X]

/-- Every step of the trace comes with the newly frozen atoms it releases
inside the given destination cell. -/
inductive Ledger (w : A → K) (space : A → Bool) (x : X)
    (allowed : Fin D → X → Prop) (e : K) :
    (A → Status D) → List (Sample K X T D × T) → (A → Status D) → Prop
  | nil (a : A → Status D) : Ledger w space x allowed e a [] a
  | cons {a a' : A → Status D} {c : A → Status.Action D} {b : Sample K X T D}
      {t : T} {tail : List (Sample K X T D × T)} :
      Observed w a c b → WidthTests b e → Charges allowed b e →
      Credit w space x a c b →
      Ledger w space x allowed e (fun r => (a r).act (c r)) tail a' →
      Ledger w space x allowed e a ((b,t) :: tail) a'

variable {allowed : Fin D → X → Prop} {e : K} {path : List (Sample K X T D × T)}

omit [IsStrictOrderedRing K] in
theorem Ledger.trace (h : Ledger w space x allowed e a path a') :
    Trace w allowed e a path a' := by
  induction h with
  | nil => exact .nil _
  | cons ho ht hg _ _ ih => exact .cons ho ht hg ih

variable [Fintype T] [Nonempty T]

theorem Ledger.bound (h : Ledger w space x allowed e a path a') (hw : ∀ r, 0 ≤ w r) :
    supplied e (some x) (path.map fun bt => bt.1.step) ≤ remaining w space a := by
  induction h with
  | nil =>
    apply sum_nonneg
    intro r _
    split <;> first | exact hw r | exact le_rfl
  | cons _ _ _ hc _ ih =>
    rw [List.map_cons, supplied]
    exact (add_le_add le_rfl ih).trans (hc.balance hw)

/-- The planned charge fits beside the home envelopes. All supplied mass is
accounted for using only the cell's initially free width. -/
theorem Ledger.capacity (h : Ledger w space x allowed e a path a')
    (hw : ∀ r, 0 ≤ w r) (h₁ : ∑ r, w r = 1) {first : Fin D}
    (hs : ∀ r, (a r).point = .available first)
    (he : 0 < e) (hm : Nested allowed)
    {home width : K} (hhome : home + (∑ r, if space r then w r else 0) ≤ width) :
    home + Sample.allocated first e path (some x) ≤ width := by
  apply (h.trace.from_start hw h₁ hs).cell he hm x
  apply le_trans _ hhome
  apply add_le_add le_rfl
  apply (h.bound hw).trans
  apply sum_le_sum
  intro r _
  by_cases hr : space r
  · rw [ite_eq_left hr]
    split <;> first | exact hw r | exact le_rfl
  · simp [hr]

end Release

end DSA.Reserve
