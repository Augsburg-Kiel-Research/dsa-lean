/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.CalendarOrder
public import DSA.Hardness.CalendarStart

@[expose] public section

/-!
# Rank readings of regular rooms

After initialization each role has one well-defined rank in each room.
The rank cannot change without a replacement. Across a replacement the
two ranks are ordered by the event offsets of the departing and arriving
requests. The actual four heights give the room load at each checkpoint.
-/

namespace DSA.Hardness.Calendar
open Finset

variable {m U : ℕ}

structure Reading (C : Calendar m) (U : ℕ) (Room : Type) where
  x : ℕ → Fin 4 → Room → Fin m
  inj : ∀ n, 3 ≤ n → n ≤ C.last → ∀ a, Function.Injective (x n a)
  stay : ∀ n, 3 ≤ n → n+1 ≤ C.last → ∀ a, C.replace (n+1) a = false → x (n+1) a = x n a
  order : ∀ n, 3 ≤ n → n+1 ≤ C.last → ∀ a, C.replace (n+1) a = true → ∀ r,
    C.delay (n+1) a (x n a r) ≤ C.delay (n+1) a (x (n+1) a r)
  load : ∀ n, 3 ≤ n → n ≤ C.last → ∀ r,
    (∑ a, C.tape.height (C.current n a (x n a r))) ≤ 4*U

variable {C : Calendar m}

/-- A reading exists without any lower bound on m. For indices outside
the observation period, use the ranks at the fourth checkpoint. -/
theorem Prepared.reading (p : C.Prepared U) {Room : Type} {f : Room → Finset C.Job}
    (h : p.checks.Regular f) : Nonempty (C.Reading U Room) := by
  let clamp (n : ℕ) := if 3 ≤ n ∧ n ≤ C.last then n else 3
  have avail (n : ℕ) (a : Fin 4) (r : Room) :
      ∃ z, C.current (clamp n) a z ∈ f r := by
    have := p.long
    exact (p.unique_rank h r (n := clamp n) (by unfold clamp; split <;> omega)
      (by unfold clamp; split <;> omega) a).exists
  choose x hx using avail
  have selected (n : ℕ) (hn : 3 ≤ n) (hl : n ≤ C.last) (a : Fin 4) (r : Room) :
      C.current n a (x n a r) ∈ f r := by
    simpa only [clamp, ite_eq_left (And.intro hn hl)] using hx n a r
  have unique (n : ℕ) (hn : 3 ≤ n) (hl : n ≤ C.last) (a : Fin 4) (r : Room)
      (z : Fin m) (hz : C.current n a z ∈ f r) : z = x n a r :=
    (p.unique_rank h r hn hl a).unique hz (selected n hn hl a r)
  refine ⟨⟨x, ?_, ?_, ?_, ?_⟩⟩
  · intro n hn hl a r s e
    by_contra ne
    have hr := selected n hn hl a r
    rw [e] at hr
    exact disjoint_left.mp (h.separate r s ne) hr (selected n hn hl a s)
  · intro n hn hl a ha
    funext r
    apply unique n hn (by omega) a r
    rw [← C.current_stay n a _ ha]
    exact selected _ (by omega) hl a r
  · intro n hn hl a ha r
    have single (b : Fin 4) : C.replace (n+1) b = true ↔ b = a := by
      exact ⟨fun hb => (p.single _ (by omega) hl).unique hb ha, fun e => e.symm ▸ ha⟩
    exact C.delay_order (f r) p.big p.low (h.capacity r) hl a single _ _
      (selected n hn (by omega) a r) (selected (n+1) (by omega) hl a r)
      (fun b _ => ⟨_,selected n hn (by omega) b r⟩)
  · intro n hn hl r
    have one (a : Fin 4) : C.ranks (f r) n a = {x n a r} := by
      ext z
      rw [mem_ranks, mem_singleton]
      exact ⟨unique n hn hl a r z, fun e => e.symm ▸ selected n hn hl a r⟩
    have cap := h.capacity r (C.checkpoint n)
    rw [C.present_sum _ n hl] at cap
    simpa only [one, sum_singleton] using cap

end DSA.Hardness.Calendar
