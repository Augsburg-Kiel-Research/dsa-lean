/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import DSA.Hardness.GridBand
import Mathlib.Tactic.Choose

@[expose] public section

/-!
# One simultaneous division in all the chambers
-/

namespace DSA.Hardness.Grid.Band
open Finset Spacing Prefix

variable {ι J : Type} [Fintype ι] [Fintype J] {K T D a N : ℕ}
    (B : Band ι (K+T)) {P : Prefix J} {z : P.Next → ℕ} {ha : 0 < a}

theorem advance_all (hn : N%2 = 1) (total : K+T = B.walls.card + K + D)
    (hu : P.Uniform (21*a)) (hp : (P.extend ha).Packed z (K+T))
    (h : B.Safe (P.extend ha) z)
    (full : ∀ t : ℕ, t ≤ P.T+8 → (P.extend ha).input.load t = K)
    (d : ∀ i, ((B.c i).line (P.line (by omega) hu hp.restrict)
      (h.restrict.last i _ hu hp.restrict)).Mark N) :
    ∃ d' : ∀ i, ((B.c i).line ((P.extend ha).line (by omega) (P.next_uniform ha) hp)
      (h.last i _ (P.next_uniform ha) hp)).Mark (3*N),
      (∑ i, potential (d' i))*a ≤ (∑ i, potential (d i))*(3*a) + 120*D := by
  let R := P.roundData hu hp full
  let v (r : Bool) (j : Fin 5) := B.holes (P.extend ha) z (P.phaseStart r + j.val)
  let f (r : Bool) (i : ι) := cost (fun j => (B.c i).between (v r j))
  have small (r : Bool) : ∑ i, f r i ≤ 5*D := by
    apply B.total_cost (v r)
    intro j
    apply h.holes_card hp _ total
    exact full _ (by cases r <;> simp [phaseStart] <;> omega)
  have pick (i : ι) :
      ∃ t : ((B.c i).line ((P.extend ha).line (by omega) (P.next_uniform ha) hp)
        (h.last i _ (P.next_uniform ha) hp)).Mark (3*N),
        potential t*a ≤ potential (d i)*(3*a) + 15*f true i + 9*f false i := by
    let r := (B.c i).localRound R (h.restrict.last i _ hu hp.restrict)
      (h.last i _ (P.next_uniform ha) hp) (h.clean i hu hp true) (h.clean i hu hp false)
    exact Grid.advance r (d i) hn (B.covered h i hu hp true) (B.covered h i hu hp false)
  choose d' hd using pick
  refine ⟨d',?_⟩
  have b := sum_le_sum (s := univ) (fun i _ => hd i)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum] at b
  have := small true
  have := small false
  omega

end DSA.Hardness.Grid.Band
