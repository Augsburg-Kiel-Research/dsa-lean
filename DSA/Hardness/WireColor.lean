/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.Hardness.WireColorProof
public import DSA.Hardness.WireClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime

@[expose] public section

/-!
# Polynomial-time simultaneous greedy coloring

The loop carries just one vector of colors. Even on invalid inputs,
each entry is bounded by the supplied size of the color pool.
-/

namespace DSA.Hardness.Wire
open Turing.MultiTapeTM ComputableInPolyTime

namespace Color

variable {α : Type} {e : α ↪ List Bool} {s : α → List Job} {i j R : α → ℕ}
    {c : α → List ℕ}

@[fun_prop]
theorem poly_start (hs : ComputableInPolyTime s e (encList encJob))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => start (s x) (i x)) e encUnary :=
  (listGetDWithInput hs hi (0,0,0)).fst'

@[fun_prop]
theorem poly_stop (hs : ComputableInPolyTime s e (encList encJob))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => stop (s x) (i x)) e encUnary :=
  (listGetDWithInput hs hi (0,0,0)).snd'.fst'

@[fun_prop]
theorem poly_before (hs : ComputableInPolyTime s e (encList encJob))
    (hi : ComputableInPolyTime i e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => before (s x) (i x) (j x)) e encBool := by
  polytime [before,earlier]

theorem poly_blocked (hs : ComputableInPolyTime s e (encList encJob))
    (hc : ComputableInPolyTime c e (encList encUnary))
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => blocked (s x) (c x) (i x)) e (encList encUnary) := by
  have p := fst e encUnary
  have q := snd e encUnary
  have h := filterWithInput (test := fun x j => before (s x) (i x) j)
    (range.comp hs.length_list') (poly_before (hs.comp p) (hi.comp p) q)
  exact mapWithInput h (listGetDWithInput (hc.comp p) q 0)

theorem poly_fresh (hR : ComputableInPolyTime R e encUnary)
    (hc : ComputableInPolyTime c e (encList encUnary)) :
    ComputableInPolyTime (fun x => fresh (R x) (c x)) e encUnary := by
  apply findIdxWithInput (pred := fun x k => decide ((c x).count k = 0)) (range.comp hR)
  have count := countWithInput (hc.comp (fst e encUnary)) (snd e encUnary)
  polytime

abbrev encInput := encProd encUnary (encList encJob)
abbrev encColors := encList encUnary

theorem poly_step :
    ComputableInPolyTime (fun z : (ℕ × List Job) × List ℕ => step z.1.1 z.1.2 z.2)
      (encProd encInput encColors) encColors := by
  have p := fst encInput encColors
  have q := snd encInput encColors
  have t := fst (encProd encInput encColors) encUnary
  exact listTabulate p.snd'.length_list' (poly_fresh (p.fst'.comp t)
    (poly_blocked (p.snd'.comp t) (q.comp t) (snd _ _)))

theorem state_bound (R : ℕ) (s : List Job) (n : ℕ) :
    (encColors ((step R s)^[n] [])).length ≤ s.length * (2*R+1) := by
  cases n with
  | zero => simp [encColors]
  | succ n =>
    rw [Function.iterate_succ_apply']
    let u := step R s ((step R s)^[n] [])
    have small (k : ℕ) (hk : k ∈ u) : (encUnary k).length ≤ R := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
      rw [encUnary_apply,List.length_replicate]
      exact fresh_le _ _
    have bound := length_encList_le encUnary u small
    rw [show u.length = s.length from length_step _ _ _] at bound
    exact bound

end Color

theorem poly_colors :
    ComputableInPolyTime (fun z : ℕ × List Job => colors z.1 z.2)
      (encProd encUnary (encList encJob)) (encList encUnary) := by
  have r := fst encUnary (encList encJob)
  have n := (snd encUnary (encList encJob)).length_list'
  have size := unary_mul' n (unary_add' (unary_mul' (const 2) r) (const 1))
  have budget : ComputableInPolyTime (fun z : ℕ × List Job => z.2.length * (2*z.1+1))
      Color.encInput encUnary := size
  have loop := ComputableInPolyTime.iterateWith
    (encIn := Color.encInput) (encPar := Color.encInput) (encState := Color.encColors)
    (par := id) (count := fun z => z.2.length) (init := fun _ => [])
    (step := fun z => Color.step z.1 z.2) id' n (const []) Color.poly_step
    (ComputableInPolyTime.polyBounded budget) (fun z i _ => Color.state_bound z.1 z.2 i)
  exact loop

end DSA.Hardness.Wire
