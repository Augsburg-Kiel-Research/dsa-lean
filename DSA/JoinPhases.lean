/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinSplit
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# An accounting lemma for pointwise boxing

Work on a finite schedule of phases with m event slots each. Arrivals
use odd phases and departures use even phases. Slot zero is empty.
A box may close and reopen arbitrarily. We count it only at slots
where it has an active member.
-/

namespace DSA.Join.Phases
open Finset
open scoped Classical

structure Schedule (α : Type) (m R : ℕ) where
  enter : α → ℕ
  leave : α → ℕ
  x : α → ℕ
  y : α → ℕ
  w : α → ℕ
  width : 0 < m
  ordered : ∀ i, enter i < leave i
  bound : ∀ i, leave i < R
  odd : ∀ i, enter i % 2 = 1
  even : ∀ i, leave i % 2 = 0
  xb : ∀ i, x i < m
  yb : ∀ i, y i < m
  wb : ∀ i, w i ≤ m
  distinct : ∀ i j, enter i = enter j → leave i = leave j →
    x i < x j + w i → x j < x i + w i →
    y i < y j + w i → y j < y i + w i → i = j

namespace Schedule

variable {α β : Type} {m R : ℕ} (T : Schedule α m R)

def start (i : α) := T.enter i * m + T.x i + 1
def stop (i : α) := T.leave i * m + T.y i + 1

theorem start_gt (i) : T.enter i * m < T.start i := by unfold start; omega
theorem start_le (i) : T.start i ≤ (T.enter i+1)*m := by
  rw [start,add_mul,one_mul]; have := T.xb i; omega
theorem stop_gt (i) : T.leave i * m < T.stop i := by unfold stop; omega
theorem stop_le (i) : T.stop i ≤ (T.leave i+1)*m := by
  rw [stop,add_mul,one_mul]; have := T.yb i; omega

theorem valid (i) : T.start i < T.stop i :=
  lt_of_le_of_lt ((T.start_le i).trans (Nat.mul_le_mul_right _ (T.ordered i))) (T.stop_gt i)

def instanceOf : Instance α where
  start i := T.start i
  stop i := T.stop i
  height _ := 1
  valid i := by exact_mod_cast T.valid i
  pos _ := zero_lt_one

variable [Fintype α]

def live (s : ℕ) := univ.filter (fun i => T.start i ≤ s ∧ s < T.stop i)

@[simp] theorem mem_live {s i} : i ∈ T.live s ↔ T.start i ≤ s ∧ s < T.stop i :=
  mem_filter.trans (and_iff_right (mem_univ i))

theorem endpoint {p i} : i ∈ T.live (p*m) ↔ T.enter i < p ∧ p ≤ T.leave i := by
  rw [mem_live]
  have hs : T.start i ≤ p*m ↔ T.enter i < p :=
    ⟨fun h => lt_of_not_ge (fun hn => (T.start_gt i).not_ge (h.trans
       (Nat.mul_le_mul_right _ hn))),fun h => (T.start_le i).trans (Nat.mul_le_mul_right _ h)⟩
  have ht : p*m < T.stop i ↔ p ≤ T.leave i :=
    ⟨fun h => le_of_not_gt (fun hn => h.not_ge ((T.stop_le i).trans
       (Nat.mul_le_mul_right _ hn))),fun h => lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (T.stop_gt i)⟩
  exact and_congr hs ht

theorem arrival (i) : i ∈ T.live ((T.enter i+1)*m) :=
  T.endpoint.mpr ⟨Nat.lt_succ_self _,T.ordered i⟩

theorem departure (i) : i ∈ T.live (T.leave i*m) :=
  T.endpoint.mpr ⟨T.ordered i,le_rfl⟩

theorem increasing {p s : ℕ} (ho : p % 2 = 1) (hs : p*m ≤ s)
    (ht : s ≤ (p+1)*m) : T.live s ⊆ T.live ((p+1)*m) := by
  intro i hi
  rw [endpoint]
  obtain ⟨ha,hb⟩ := T.mem_live.mp hi
  have hu : T.enter i < p+1 := by
    by_contra! h
    exact (T.start_gt i).not_ge ((ha.trans ht).trans (Nat.mul_le_mul_right _ h))
  have hv : p ≤ T.leave i := by
    by_contra! h
    exact hb.not_ge (((T.stop_le i).trans (Nat.mul_le_mul_right _ h)).trans hs)
  have := T.even i
  exact ⟨hu,by omega⟩

theorem decreasing {p s : ℕ} (he : p % 2 = 0) (hs : p*m ≤ s)
    (ht : s ≤ (p+1)*m) : T.live s ⊆ T.live (p*m) := by
  intro i hi
  rw [endpoint]
  obtain ⟨ha,hb⟩ := T.mem_live.mp hi
  have hu : T.enter i < p+1 := by
    by_contra! h
    exact (T.start_gt i).not_ge ((ha.trans ht).trans (Nat.mul_le_mul_right _ h))
  have hv : p ≤ T.leave i := by
    by_contra! h
    exact hb.not_ge (((T.stop_le i).trans (Nat.mul_le_mul_right _ h)).trans hs)
  have := T.odd i
  exact ⟨by omega,hv⟩

noncomputable def cohort (p : ℕ) := T.live (p*m) ∪ T.live ((p+1)*m)

noncomputable def members (box : α → β) (r : β) (s : ℕ) :=
  (T.live s).filter fun i => box i = r

@[simp] theorem mem_members {box : α → β} {r : β} {i s} :
    i ∈ T.members box r s ↔ i ∈ T.live s ∧ box i = r := mem_filter

def Vacant (box : α → β) (b : ℕ) (r : β) (s : ℕ) :=
  (T.members box r s).Nonempty ∧ (T.members box r s).card < b

structure Packing (box : α → β) (b D : ℕ) : Prop where
  cap : ∀ r s, (T.members box r s).card ≤ b
  cost : ∀ s, b * ((T.live s).image box).card ≤ (T.live s).card + D

end Schedule
end DSA.Join.Phases
