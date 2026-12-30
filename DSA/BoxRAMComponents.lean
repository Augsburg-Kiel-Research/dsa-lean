/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.BoxRAMProgram

@[expose] public section

/-!
# A single stream for all auxiliary bands

A bit marks the first arrival in each nonempty band. A strict hole
or a band transition opens a new component. Every output triple
records a label, its one-based component number and the remainder
of the row number modulo the box height.
-/
namespace DSA.RAM.Recover
open Block Box.Fast
open scoped DSA.RAM.Block
variable {b n i j d k W : ℕ} {l r c : ℕ → ℕ} {X : Instance ℕ}
    {xs ys zs : List ℕ} {gs : List (List ℕ)}

abbrev Job := Bool × ℕ
def tailJobs (xs : List ℕ) : List Job := xs.map fun i => (false,i)
def line : List ℕ → List Job
  | [] => []
  | i::xs => (true,i)::tailJobs xs

def tasks (gs : List (List ℕ)) := gs.flatMap line

def tag (c : ℕ → ℕ) (b d i : ℕ) := [(i:ℤ),(d:ℤ),(c i % b:ℕ)]

def code (c : ℕ → ℕ) (b : ℕ) : ℕ → List (List ℕ) → List ℤ
  | _, [] => []
  | d, g::gs => (g.reverse.flatMap (tag c b d)) ++ code c b (d+1) gs

def cut (l : ℕ → ℕ) (h : ℕ) (j : Job) := j.1 || decide (h < l j.2)
def far (l r : ℕ → ℕ) (h : ℕ) (j : Job) :=
  if cut l h j then r j.2 else max h (r j.2)
def number (l : ℕ → ℕ) (h d : ℕ) (j : Job) := if cut l h j then d+1 else d

def output (l r c : ℕ → ℕ) (b : ℕ) : ℕ → ℕ → List Job → List ℤ
  | _, _, [] => []
  | h, d, j::js =>
    let d' := number l h d j
    tag c b d' j.2 ++ output l r c b (far l r h j) d' js

theorem restart (l r c : ℕ → ℕ) (b h d : ℕ) (gs : List (List ℕ)) :
    output l r c b h d (tasks gs) = output l r c b 0 d (tasks gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | nil => exact ih
    | cons i xs => rfl

theorem code_append (c : ℕ → ℕ) (b d : ℕ) (gs hs : List (List ℕ)) :
    code c b d (gs ++ hs) = code c b d gs ++ code c b (d+gs.length) hs := by
  induction gs generalizing d with
  | nil => simp [code]
  | cons g gs ih =>
    simp only [code,List.cons_append,List.length_cons,ih,List.append_assoc]
    rw [show d+1+gs.length = d+(gs.length+1) by omega]

structure Ranked (X : Instance ℕ) (l r : ℕ → ℕ) : Prop where
  start : ∀ i, X.start i = (l i:ℚ)
  stop : ∀ i, X.stop i = (r i:ℚ)

theorem sweep_length (X : Instance ℕ) (g xs : List ℕ) (h : ℚ) :
    0 < (sweep X h g xs).length := by
  induction xs generalizing g h with
  | nil => simp [sweep]
  | cons i xs ih =>
    rw [sweep];split
    · simp
    · exact ih _ _

theorem sweep_eq (h : Ranked X l r) (c : ℕ → ℕ) (b d hi : ℕ) (ys xs : List ℕ)
    (gs : List (List ℕ)) :
    let a := sweep X hi ys xs
    ys.reverse.flatMap (tag c b d) ++ output l r c b hi d (tailJobs xs ++ tasks gs) =
      code c b d a ++ output l r c b 0 (d+(a.length-1)) (tasks gs) := by
  induction xs generalizing ys d hi with
  | nil =>
    simp only [tailJobs,List.map_nil,List.nil_append,sweep,code,List.append_nil,
      List.length_cons,List.length_nil,Nat.add_zero,Nat.sub_self]
    rw [restart]
  | cons i xs ih =>
    simp only [tailJobs,List.map_cons,List.cons_append,output,sweep,h.start,h.stop,Nat.cast_lt,
      number,far,cut,Bool.false_or,decide_eq_true_eq]
    by_cases hl : hi < l i
    · simp only [hl,↓reduceIte,code,List.append_assoc,List.length_cons,Nat.add_sub_cancel]
      have he := ih (d+1) (r i) [i]
      have hn : 0 < (sweep X (r i:ℚ) [i] xs).length := sweep_length _ _ _ _
      rw [show d+(sweep X (r i:ℚ) [i] xs).length =
        d+1+((sweep X (r i:ℚ) [i] xs).length-1) by omega]
      simpa only [List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        tailJobs] using congrArg (ys.reverse.flatMap (tag c b d) ++ ·) he
    · simp only [hl,↓reduceIte,← Nat.cast_max]
      have he := ih d (max hi (r i)) (i::ys)
      simpa only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc,tailJobs] using he

theorem groups_eq (h : Ranked X l r) (c : ℕ → ℕ) (b d : ℕ) (gs : List (List ℕ)) :
    output l r c b 0 d (tasks gs) = code c b (d+1) (gs.flatMap (components X)) := by
  induction gs generalizing d with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | nil => exact ih d
    | cons i xs =>
      let a := sweep X (r i:ℚ) [i] xs
      have he := sweep_eq h c b (d+1) (r i) [i] xs gs
      have ha : 0 < a.length := sweep_length _ _ _ _
      simp only [List.reverse_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil] at he
      simp only [tasks,List.flatMap_cons,line,List.cons_append,output,far,number,cut,Bool.true_or,
        ↓reduceIte,components,h.stop,code_append]
      change _ ++ output _ _ _ _ _ _ (tailJobs xs ++ tasks gs) = _
      rw [he,ih]
      change code c b (d+1) a ++ code c b (d+1+(a.length-1)+1) _ = _
      rw [show d+1+(a.length-1)+1 = d+1+a.length by omega]

end DSA.RAM.Recover
