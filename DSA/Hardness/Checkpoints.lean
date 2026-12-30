/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Blue
public import DSA.Hardness.Address

@[expose] public section

/-!
# Tests on a fixed set of rooms

A single subset of request identities describes a room for the entire
suffix. Only its load is constrained at intermediate slots. At checkpoints
we also record either fullness or the number of active requests. In
particular, regularity makes no reference to a vertical ordering.
-/

namespace DSA.Hardness.Prefix
open Finset

variable {I : Type} [Fintype I] (S : Prefix I) {m U k L q : ℕ}

noncomputable def present (s : Finset I) (t : ℕ) : Finset I := by
  classical
  exact (S.input.live t).filter (· ∈ s)

@[simp] theorem mem_present {s : Finset I} {t : ℕ} {i : I} :
    i ∈ S.present s t ↔ S.Active i t ∧ i ∈ s := by
  classical
  simp [present]

theorem load_nat (t : ℕ) :
    S.input.load t = ↑(∑ i ∈ S.input.live t, S.height i) := by
  rw [Instance.load, Nat.cast_sum]
  exact sum_congr rfl fun i _ => S.integral i

/-- Slot numbers are local to the suffix. -/
structure Checks (m U k : ℕ) where
  first : Fin 4 → ℕ
  later : Fin k → ℕ
  lower : ∀ i, U-1 ≤ S.height i
  full : ∀ t, (∑ i ∈ S.input.live (first t), S.height i) = m * (4*U)
  count : ∀ t, (S.input.live (later t)).card = 4*m

variable {S}

structure Checks.Regular (c : S.Checks m U k) {Room : Type} (f : Room → Finset I) : Prop where
  separate : ∀ r p, r ≠ p → Disjoint (f r) (f p)
  capacity : ∀ r t, (∑ i ∈ S.present (f r) t, S.height i) ≤ 4*U
  full : ∀ r t, (∑ i ∈ S.present (f r) (c.first t), S.height i) = 4*U
  count : ∀ r t, (S.present (f r) (c.later t)).card = 4

variable {v w : Fin 3 → Fin m → Fin q}

/-- The obligation on the suffix, common to DSA and tests without
contiguous addresses. Requests in no regular room can be ignored. -/
def Checks.Reads (c : S.Checks m U k) (v : Fin 3 → Fin m → Fin q) : Prop :=
  ∀ {Room : Type} [Fintype Room] (f : Room → Finset I), c.Regular f →
    Fintype.card Room ≤ m ∧ ∃ M : Finset (Fin m),
      (∀ g, Set.InjOn (v g) ↑M) ∧ q - (m - Fintype.card Room) ≤ M.card

theorem Checks.reads_of_trace (c : S.Checks m U k)
    (hu : 6 ≤ U) (hq : q ≤ m) (hL : m ≤ 2^L)
    (hw : ∀ g p, p.val < q → (w g p).val = p.val)
    (trace : ∀ {Room : Type} [Fintype Room] (f : Room → Finset I), c.Regular f →
      Nonempty (Address.Trace Room U L v w)) : c.Reads v := by
  intro Room _ f h
  obtain ⟨a⟩ := trace f h
  exact Ranks.extract_of_tests (i := a.triple.rank) (s := fun g => (a.coord g).rank)
    hq hL a.triple.injective (fun g => (a.coord g).injective) hw
    (a.vw hu hL) (a.wv hu hL) (a.plus hu) (a.minus hu hL)

end DSA.Hardness.Prefix
