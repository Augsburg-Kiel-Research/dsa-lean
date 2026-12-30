/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.TestLock

@[expose] public section

/-!
# Selection across two coordinate phases

The two coordinate roles agree at each locked reading. Between readings
their classes move in opposite directions, even across a synchronization
that can reorder all positions within a class. Thus the selection of a
room is independent of which coordinate is being verified.
-/

namespace DSA.Hardness.Tests.History
open Ranks

variable {m q U n L : ℕ} {Room : Type} {h : History m Room}
    {v W : Fin 3 → Fin m → Fin q} {g k : Fin 3}

/-- During an ordinary phase the two class inequalities follow from
the corresponding inequalities on the ranks themselves. -/
theorem phase_class (run : Along (h.Step q U) n (phase v W L g))
    (r : Room) {i j : ℕ} (hi : n ≤ i) (hij : i ≤ j) (hj : j ≤ n+16*L) :
    classCode q (h.x i 2 r).val ≤ classCode q (h.x j 2 r).val ∧
    classCode q (h.x j 3 r).val ≤ classCode q (h.x i 3 r).val := by
  have bound : j ≤ n+(phase v W L g).length := by rwa [length_phase]
  have pos := moves run (phase_order v W L g 2) r hi hij bound
  have neg := moves run (phase_order v W L g 3) r hi hij bound
  change m-1-(h.x i 3 r).val ≤ m-1-(h.x j 3 r).val at neg
  have := (h.x i 3 r).isLt
  have := (h.x j 3 r).isLt
  exact ⟨monotone_classCode q pos, monotone_classCode q (by omega)⟩

/-- At the two readings a room is either distinguished both times
or nondistinguished both times. -/
theorem switch_eq (prev : Along (h.Step q U) n (phase v W L g))
    (link : Along (h.Step q U) (n+16*L) (sync m))
    (next : Along (h.Step q U) (n+16*L+2) (phase v W L k))
    (hp : h.Locked 2 3 (n+4*L) (n+12*L))
    (hn : h.Locked 2 3 (n+16*L+2+4*L) (n+16*L+2+12*L)) (r : Room) :
    (h.x (n+16*L+2+4*L) 2 r).val < q ↔ (h.x (n+4*L) 2 r).val < q := by
  obtain ⟨p₁,p₂⟩ := phase_class prev r (i := n+4*L) (j := n+16*L)
    (by omega) (by omega) le_rfl
  obtain ⟨b₁,b₂⟩ := sync_class link r
  obtain ⟨n₁,n₂⟩ := phase_class next r (i := n+16*L+2) (j := n+16*L+2+4*L)
    le_rfl (by omega) (by omega)
  rw [(hp r _ le_rfl (by omega)).2] at p₂
  rw [(hn r _ le_rfl (by omega)).2] at n₂
  have eq := le_antisymm (p₁.trans (b₁.trans n₁)) (n₂.trans (b₂.trans p₂))
  unfold classCode at eq
  split at eq <;> split at eq <;> omega

end DSA.Hardness.Tests.History
