/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.Along
public import DSA.Hardness.Two

@[expose] public section

/-!
# Simulating comparisons on ranks

Only the four rank maps and the comparison bits matter for the lock
argument. We construct a history of the shorter instruction sequence.
Its heights serve solely to certify the inequalities used in that
argument. No jobs are added to the instance.
-/

namespace DSA.Hardness.Two

open Tests

abbrev Map4 (m : ℕ) (R : Type) := Fin 4 → R → Fin m
abbrev Levels (m : ℕ) := Fin 4 → Fin m → ℕ
abbrev equalHeight (m : ℕ) : Levels m := fun _ _ => 6

variable {m q : ℕ} {R : Type}

def Inj (x : Map4 m R) := ∀ a, Function.Injective (x a)

inductive Walk (q : ℕ) : Map4 m R → Levels m → Code m → Map4 m R → Levels m → Prop
  | nil {x h} (inj : Inj x) : Walk q x h [] x h
  | cons {x h y k z w u} {s : Act m}
      (inj : Inj x)
      (ht : ∀ a i, k a i = if a = s.role then s.height 6 i else h a i)
      (stay : ∀ a, a ≠ s.role → y a = x a)
      (order : ∀ r, s.delay q (x s.role r) ≤ s.delay q (y s.role r))
      (load : ∀ r, (∑ a, k a (y a r)) ≤ 4*6)
      (rest : Walk q y k u z w) : Walk q x h (s::u) z w

namespace Walk

variable {x y z : Map4 m R} {h k w : Levels m} {u v : Code m}

theorem append (a : Walk q x h u y k) (b : Walk q y k v z w) :
    Walk q x h (u ++ v) z w := by
  induction a with
  | nil => exact b
  | cons inj ht stay order load _ ih => exact .cons inj ht stay order load (ih b)

theorem realize (p : Walk q x h u y k) :
    ∃ r : History m R, r.x 0 = x ∧ r.ht 0 = h ∧ Along (r.Step q 6) 0 u ∧
      ∀ n, n ≤ u.length → Inj (r.x n) := by
  induction p with
  | nil inj =>
    exact ⟨⟨fun _ => _, fun _ => _⟩,rfl,rfl,along_nil,fun _ _ => inj⟩
  | @cons x h y k z w u s inj ht stay order load _ ih =>
    obtain ⟨r,hx,hh,inst,hi⟩ := ih
    subst y k
    let r' : History m R := ⟨fun n => Nat.casesOn n x r.x, fun n => Nat.casesOn n h r.ht⟩
    refine ⟨r',rfl,rfl,along_cons.mpr ⟨⟨ht,stay,order,load⟩,?_⟩,?_⟩
    · intro i a ha
      have step := inst i a ha
      rw [Nat.zero_add] at step
      rw [Nat.add_comm 1 i]
      exact ⟨step.ht,step.stay,step.order,step.load⟩
    · rintro (_|n) hn
      · exact inj
      · exact hi n (by simpa using hn)

theorem run (p : Walk q x (equalHeight m) u y k) :
    ∃ r : History m R, r.Run q 6 u := by
  obtain ⟨r,_,hh,hs,hi⟩ := p.realize
  exact ⟨r,hh,hs,hi⟩

end Walk
end DSA.Hardness.Two
