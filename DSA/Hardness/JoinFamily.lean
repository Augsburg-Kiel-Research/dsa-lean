/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.JoinBisection
public import DSA.Hardness.JoinGain
public import DSA.Hardness.JoinLoss
public import DSA.Hardness.TwoBisect

@[expose] public section

/-!
# Joining adjacent halves of a single queue

For each admissible length we obtain a genuine operation on two
finite instances. The pairs are specified by their common label.
The two inputs to the argument are the doubled routing plan and
the matching deficit for the very same list of triples.
-/

namespace DSA.Hardness.Joining
open Finset Prefix Join

variable {m q ℓ L z : ℕ} {v W : Fin 3 → Fin m → Fin q}

namespace Family
variable (p : Family m ℓ L z)
include p

theorem pair_join (hq : q ≤ m) (hw : Lists v W) (plan : DSA.Hardness.Plan v W 2)
    (bad : ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m/4 ≤ q) :
    PairGain (K m) L := by
  let P := (front ℓ z).P
  let C := suffix v W L p.pos
  have large : ∀ j, 6 ≤ P.height j := Two.prefix_min _ _
  have low : ∀ i, 3 ≤ C.tape.height i ∧ C.tape.height i ≤ 4 :=
    Two.compile_bounds (Two.program v W L) q 3 p.pos (by decide)
  have hc : Queue.Compatible C.tape.input (C.queueTag 3) :=
    Two.queues (Two.program v W L) q 3 p.pos (by decide)
  obtain ⟨init,split,hopt⟩ := splice_bisection P C.tape (C.queueTag 3) large low hc
  have labels := Prefix.queue_count p.standard.size p.ternary p.bits p.start (by decide : 0 < 2)
  have fit : (P.bisect C.tape).Feasible (K m : ℝ) :=
    Two.bisect_feasible (L := L) plan p.pos _ _ p.width
  have gap := p.unsplit_gap hq hw bad (opt_feasible _)
  exact split.gain labels (by unfold K; have := p.size; omega) p.standard.pos (p.unsplit_peak hw)
    (hopt.trans (opt_le fit)) gap

omit p in
theorem data (m : ℕ) :
    ∃ (q : ℕ) (v W : Fin 3 → Fin m → Fin q), q ≤ m ∧ Lists v W ∧
      Nonempty (DSA.Hardness.Plan v W 2) ∧
      ∀ M : Finset (Fin m), (∀ g, Set.InjOn (v g) ↑M) → M.card + m/4 ≤ q := by
  obtain ⟨q,v,w,hq,bounds,cover,bad⟩ := Parity.obstruction m
  obtain ⟨W,hw⟩ := make_lists v (covered_surjective v (by decide : 0 < 2) cover)
  exact ⟨q,v,W,hq,hw,plan_of_cover v hq hw w (fun i => (bounds i).2) cover,bad⟩

theorem result : PairGain (K m) L := by
  obtain ⟨_,_,_,hq,hw,⟨plan⟩,bad⟩ := data m
  exact p.pair_join hq hw plan bad

end Family
end DSA.Hardness.Joining
