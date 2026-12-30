/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.SmallModelTime

@[expose] public section

/-!
# Polynomial-time column passes

Cap each intermediate representation using the input length and the
largest dyadic exponent, as in the elementary boxing algorithm.
-/
namespace DSA.Machine.Boxing.Fine
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open DSA.Box.Fine (Ledger)
open DSA.Box
open Algorithm (Trays Good join sing level depth level_le blank)
open Layers (Cells labels labels_time tag_exists labels_eq encode State Digits value valueFrom value_cons
  chosen record record_time select_eq owner_eq hue hue_eq hue_le container container_spec unique_group
  chosen_spec flatten_eq mem_eq Model stateCode)

open Layers (Problem cap depthOf addNew addNew_time exponent_time)

abbrev problemCode := encProd (encProd encNat encRat)
  (encProd encUnary (encProd itemCode (encList itemCode)))

def injectBand (p : Problem) (z : State) (j : ℕ) : State :=
  let now := p.2.2.2.filter fun i => decide (level p.1.2 i.1.2.2 = j)
  let b := if j = 0 then p.2.1 else 2
  advance b (accuracy p.1.1 j) p.2.2.1 (addNew z now)

def tick (p : Problem) (z : State) (j : ℕ) : State :=
  let next := injectBand p z j
  if (stateCode next).length ≤ Layers.limit (cap p) then next else ([],[])

def carryRun (p : Problem) (z : State) (n : ℕ) :=
  (List.range (n+1)).reverse.foldl (tick p) z

def run (p : Problem) := carryRun p ([],[]) (depthOf p)


theorem problem_time : ComputableInPolyTime (fun p : Problem => p) problemCode
    Layers.problemCode := by
  have hp := id' (encIn := problemCode)
  exact hp.fst'.prod ((unary_to_binary.comp hp.snd'.fst').prod hp.snd'.snd')

theorem depthOf_time : ComputableInPolyTime depthOf problemCode encUnary :=
  Layers.depthOf_time.comp problem_time

theorem cap_time : ComputableInPolyTime cap problemCode encUnary :=
  Layers.cap_time.comp problem_time

abbrev tickCode := encProd (encProd problemCode stateCode) encUnary

theorem injectBand_time : ComputableInPolyTime
    (fun p : (Problem × State) × ℕ => injectBand p.1.1 p.1.2 p.2) tickCode stateCode := by
  have ht := id' (encIn := tickCode)
  have hp := ht.fst'.fst'
  have hj := ht.snd'
  have he : ComputableInPolyTime
      (fun p : (ℚ × ℕ) × Item => decide (level p.1.1 p.2.1.2.2 = p.1.2))
      (encProd (encProd encRat encUnary) itemCode) encBool :=
    decide_eq' (exponent_time.comp ((fst _ _).fst'.prod (snd _ _))) (fst _ _).snd'
  have hnow := filterWith he (hp.fst'.snd'.prod hj) hp.snd'.snd'.snd'
  have hb := (decide_eq' hj (const 0)).ite_decide hp.snd'.fst' (const 2)
  have hs := binary_mul.comp (hp.fst'.fst'.prod (binary_pow'
    (unary_to_binary.comp (unary_succ.comp hj)) (const 2)))
  exact advance_time.comp ((hb.prod hs).prod (hp.snd'.snd'.fst'.prod
    (addNew_time.comp (ht.fst'.snd'.prod hnow))))

theorem tick_time : ComputableInPolyTime
    (fun p : (Problem × State) × ℕ => tick p.1.1 p.1.2 p.2) tickCode stateCode := by
  have ht := id' (encIn := tickCode)
  have hg := Layers.limit_time.comp (cap_time.comp ht.fst'.fst')
  have h := (unary_le' ((encoding_length stateCode).comp injectBand_time) hg).ite_decide
    injectBand_time (const ([],[]))
  apply h.of_enc_eq
  intro p
  simp only [Function.comp_apply,tick]

theorem run_time : ComputableInPolyTime run problemCode stateCode := by
  have hj := (listReverse _).comp (range.comp (unary_succ.comp depthOf_time))
  have hs : PolyBounded (fun p => (problemCode p).length) (fun p => Layers.limit (cap p)) :=
    (Layers.limit_time.comp cap_time).polyBounded_length.mono fun p => by simp [encUnary_apply]
  have h₀ (p : Problem) : (stateCode ([],[])).length ≤ Layers.limit (cap p) := by
    change 1 ≤ _
    unfold Layers.limit
    omega
  let inv := fun (p : Problem) (_ : List ℕ) (z : State) => (stateCode z).length ≤ Layers.limit (cap p)
  refine (foldlWith_spec (step := tick) id' hj (const ([],[])) tick_time inv h₀ ?_ hs
    (fun _ _ _ _ h => h)).1
  intro p done z j _ _
  unfold inv tick
  dsimp only
  split
  · assumption
  · exact h₀ p


end DSA.Machine.Boxing.Fine
