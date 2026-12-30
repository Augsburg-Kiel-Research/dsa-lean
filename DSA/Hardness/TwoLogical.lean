/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.TwoWalk

@[expose] public section

/-!
# Four logical changes from three observations

The observation at the middle supplies the tested bits. We can
interleave the two rank maps in the order required by the logical
comparison. Injectivity is needed only within each role.
-/

namespace DSA.Hardness.Two
open Tests Finset

variable {m q : ℕ} {R : Type} {x y z : Map4 m R} {a b : Fin 4} {f g : Bit m}

structure PairMove (a b : Fin 4) (x y : Map4 m R) : Prop where
  other : ∀ i, i ≠ a → i ≠ b → y i = x i
  first : ∀ r, ordinary a (x a r) ≤ ordinary a (y a r)
  second : ∀ r, ordinary b (x b r) ≤ ordinary b (y b r)

theorem PairMove.reverse (h : PairMove a b x y) : PairMove b a x y :=
  ⟨fun i hb ha => h.other i ha hb,h.second,h.first⟩

private def lower (b : Fin 4) (g : Bit m) : Levels m :=
  fun i j => if i = b then 6 - g.get j else 6

private def tested (a b : Fin 4) (f g : Bit m) : Levels m :=
  fun i j => if i = a then 6 + f.get j else lower b g i j

private theorem loadLower (b : Fin 4) (g : Bit m) (x : Map4 m R) (r : R) :
    (∑ i, lower b g i (x i r)) ≤ 4*6 := by
  calc
    _ ≤ ∑ _ : Fin 4, (6 : ℕ) := sum_le_sum fun i _ => by unfold lower; split <;> omega
    _ = _ := by simp

private theorem loadTested (ne : a ≠ b) (y : Map4 m R) (r : R)
    (ok : f.get (y a r) ≤ g.get (y b r)) :
    (∑ i, tested a b f g i (y i r)) ≤ 4*6 := by
  have entry (i : Fin 4) :
      tested a b f g i (y i r) + (if i = b then g.get (y b r) else 0) =
        6 + (if i = a then f.get (y a r) else 0) := by
    by_cases ha : i = a
    · subst i; simp [tested,ne]
    by_cases hb : i = b
    · subst i
      have := g.bound (y b r)
      simp [tested,lower,ha,Nat.sub_add_cancel (by omega : g.get (y b r) ≤ 6)]
    simp [tested,lower,ha,hb]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => entry i)
  rw [sum_add_distrib,sum_add_distrib] at e
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at e
  omega

theorem Inj.mix (hx : Inj x) (hy : Inj y) (a : Fin 4) :
    Inj (fun i => if i = a then y i else x i) := by
  intro i
  dsimp only
  split
  · exact hy i
  · exact hx i

theorem Walk.tested_pair (ne : a ≠ b) (hx : Inj x) (hy : Inj y) (hz : Inj z)
    (xy : PairMove a b x y) (yz : PairMove a b y z)
    (ok : ∀ r, f.get (y a r) ≤ g.get (y b r)) :
    Walk q x (equalHeight m) (test a b f g) z (equalHeight m) := by
  let u : Map4 m R := fun i => if i = b then y i else x i
  let v : Map4 m R := fun i => if i = a then z i else y i
  refine .cons (y := u) (k := lower b g) hx (fun _ _ => rfl) ?_ ?_ (loadLower _ _ _)
    (.cons (y := y) (k := tested a b f g) (hx.mix hy b) (fun _ _ => rfl) ?_ ?_
      (fun r => loadTested ne y r (ok r))
    (.cons (y := v) (k := lower b g) hy ?_ ?_ ?_ (loadLower _ _ _)
    (.cons (y := z) (k := equalHeight m) (hy.mix hz a) ?_ ?_ ?_ ?_ (.nil hz))))
  · intro i hi; exact (ite_eq_right hi)
  · simpa [Act.delay,u] using xy.second
  · intro i hi
    by_cases hb : i = b
    · simp [u,hb]
    exact (xy.other i hi hb).trans (ite_eq_right hb).symm
  · simpa [Act.delay,u,ne] using xy.first
  · intro i j
    by_cases ha : i = a
    · subst i; simp [lower,ne,Act.height]
    simp [tested,ha]
  · intro i hi; exact ite_eq_right hi
  · simpa [Act.delay,v] using yz.first
  · intro i j; by_cases e : i = b <;> simp [Act.height,lower,equalHeight,e]
  · intro i hi
    by_cases ha : i = a
    · simp [v,ha]
    exact (yz.other i ha hi).trans (ite_eq_right ha).symm
  · simpa [Act.delay,v,Ne.symm ne] using yz.second
  · intro r; simp [equalHeight]

end DSA.Hardness.Two
