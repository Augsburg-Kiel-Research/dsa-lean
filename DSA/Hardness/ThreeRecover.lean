/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.ThreeGood
public import DSA.Hardness.ThreeRead

@[expose] public section

/-!
# Reading a matching directly from the packed array

The two applications of the load bound preceding and following the
wall lifetimes leave at most 4uD+32 exceptions. The geometry of the
other walls gives a set of gaps of width at most 22. We use only
the jobs of the actual calendar in these gaps.
-/

namespace DSA.Hardness.Three.Array
open Finset

variable {u D m q L : ℕ} {I : Type} {S : Prefix I} {hu : 0 < u}
    {v W : Fin 3 → Fin m → Fin q}

def missing (u D : ℕ) := 6*(4*u*D+32)+D+32

theorem gaps [Fintype I] (rows : m = 2*u^2) {y : Job u I → ℕ}
    (hp : (tape u hu S).Packed y (32*m+D)) :
    ∃ A w, Narrow (wallSet y) A w ∧
      22*(m-(missing u D+(missing u D+D+1))) ≤ ∑ p ∈ A, w p := by
  subst m
  rw [← Nat.mul_assoc] at hp
  obtain ⟨R,lost,held⟩ := retained hp
  obtain ⟨_,_,_,_,blocks,bad⟩ := Held.blocks hp held lost
  exact blocks.cover bad

theorem recover (hq : q ≤ m) (hw : Lists v W) (hm : 0 < m)
    (hu' : 4 ≤ u) (rows : m = 2*u^2) (bits : L = Nat.clog 2 m) :
    let S := (tests v W L hm).tape
    ∀ D y, (tape u hu S).Packed y (32*m+D) →
      ∃ M : Finset (Fin m), (∀ i, Set.InjOn (v i) ↑M) ∧ q ≤ M.card + 299*u*D + 1976 := by
  intro S D y hp
  obtain ⟨A,w,narrow,cover⟩ := gaps rows hp
  exact array_matching_sharp hq hw hm hu' rows bits (strip rows hp) narrow cover
    (F := 4*u*D+32) (b := missing u D) (r := missing u D+D+1) le_rfl le_rfl le_rfl

end DSA.Hardness.Three.Array
