/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std

@[expose] public section

namespace DSA.Hardness.Head

/-!
## Address order in the head construction

We forget the labels of the waiting requests and allow either adjacent
one to take part in a merge. Every execution with prescribed departures
is included. To prove alternation, erase the waiting requests and read
the head as red. In this projection each step replaces one red symbol by
red, blue, red. The projection forgets no positions after the last step.
-/

inductive Job
  | head
  | waiting
  | red
  | blue
  deriving DecidableEq, Repr

open Job

abbrev Word := List Job

def initial (h : Nat) : Word := head :: List.replicate h waiting

def pair : Bool → Word
  | true => [head, waiting]
  | false => [waiting, head]

def triple : Bool → Word
  | true => [red, blue, head]
  | false => [head, blue, red]

/-- At each step the old pair is adjacent. Both orientations of the
new triple are allowed independently of the order of the old pair. -/
inductive Step : Word → Word → Prop
  | replace (L R : Word) (old new : Bool) :
      Step (L ++ pair old ++ R) (L ++ triple new ++ R)

/-- An execution consisting of exactly n successful steps. -/
inductive Run : Nat → Word → Word → Prop
  | nil (x : Word) : Run 0 x x
  | cons {x y z : Word} {n : Nat} : Step x y → Run n y z → Run (n+1) x z

def finish : Job → Job
  | head => red
  | j => j

def project : Job → Word
  | waiting => []
  | j => [finish j]

/-- The expected order, h blue requests separated and flanked by red. -/
def alternating : Nat → Word
  | 0 => [red]
  | h+1 => red :: blue :: alternating h

variable {x y : Word} {h n : Nat}

/-- The inserted pair is always in phase because the replaced symbol
is red in the projection. -/
theorem insert (L R : Word) (he : L ++ red :: R = alternating n) :
    L ++ red :: blue :: red :: R = alternating (n+1) := by
  induction n generalizing L with
  | zero =>
    cases L with
    | nil => simp [alternating] at he ⊢; exact he
    | cons j L =>
      have := congrArg List.length he
      simp only [List.length_append, List.length_cons, alternating, List.length_nil] at this
      omega
  | succ n ih =>
    match L with
    | [] =>
      exact congrArg (fun z => red :: blue :: z) he
    | [_] => simp [alternating] at he
    | j :: k :: L =>
      simp only [List.cons_append, alternating, List.cons.injEq] at he
      obtain ⟨rfl, rfl, hp⟩ := he
      exact congrArg (fun z => red :: blue :: z) (ih L hp)

theorem initial_projection (hx : x.Perm (initial h)) : x.flatMap project = alternating 0 := by
  have hw : (List.replicate h waiting).flatMap project = [] := by
    clear hx
    induction h with
    | zero => rfl
    | succ h ih => simpa only [List.replicate_succ, List.flatMap_cons, project, List.nil_append]
  have hp := hx.flatMap_right project
  rw [initial, List.flatMap_cons, hw] at hp
  exact List.perm_singleton.mp hp

theorem Step.projection (s : Step x y) (hx : x.flatMap project = alternating n) :
    y.flatMap project = alternating (n+1) := by
  cases s with
  | replace L R old new =>
    have hp : (pair old).flatMap project = [red] := by cases old <;> rfl
    have ht : (triple new).flatMap project = [red, blue, red] := by cases new <;> rfl
    simp only [List.flatMap_append, hp, ht, List.append_assoc, List.cons_append, List.nil_append]
      at hx ⊢
    exact insert _ _ hx

theorem Run.projection (r : Run h x y) (hx : x.flatMap project = alternating n) :
    y.flatMap project = alternating (n+h) := by
  induction r generalizing n with
  | nil => exact hx
  | @cons _ _ _ k s _ ih =>
    rw [show n+(k+1) = n+1+k by omega]
    exact ih (s.projection hx)

theorem Step.counts (s : Step x y) :
    y.count waiting + 1 = x.count waiting ∧ y.count head = x.count head := by
  cases s with
  | replace L R old new =>
    cases old <;> cases new <;>
      simp [pair, triple] <;> omega

theorem Run.counts (r : Run h x y) :
    y.count waiting + h = x.count waiting ∧ y.count head = x.count head := by
  induction r with
  | nil => exact ⟨rfl, rfl⟩
  | cons s _ ih => have := s.counts; omega

/-- Each prefix has one head, and the number of waiting jobs drops by
exactly one at each merge. -/
theorem remaining (hx : x.Perm (initial h)) (r : Run n x y) :
    y.count waiting + n = h ∧ y.count head = 1 := by
  have := r.counts
  have hw := hx.count_eq waiting
  have hh := hx.count_eq head
  simp [initial, List.count_replicate] at hw hh
  omega

theorem projection_without_waiting (h0 : waiting ∉ y) :
    y.map finish = y.flatMap project := by
  induction y with
  | nil => rfl
  | cons j y ih =>
    simp only [List.mem_cons, not_or] at h0
    rw [List.map_cons, List.flatMap_cons, ih h0.2]
    cases j <;> first | rfl | exact (h0.1 rfl).elim

/-- Any initial address order and any h successful choices give exactly
the alternating word, after the final head is declared red. -/
theorem alternating_of_run (hx : x.Perm (initial h)) (r : Run h x y) :
    y.map finish = alternating h := by
  have hw := (remaining hx r).1
  have hy : waiting ∉ y := List.count_eq_zero.mp (by omega)
  rw [projection_without_waiting hy]
  simpa only [Nat.zero_add] using r.projection (initial_projection hx)

theorem final_counts (hx : x.Perm (initial h)) (r : Run h x y) :
    (y.map finish).count red = h+1 ∧ (y.map finish).count blue = h ∧
    (y.map finish).length = 2*h+1 := by
  rw [alternating_of_run hx r]
  clear hx r
  induction h with
  | zero => decide
  | succ h ih => simp [alternating] <;> omega

/-- During the intended construction, the permanent pairs are all
below the head and the waiting requests are above it in departure order. -/
def forward : Nat → Word
  | 0 => [head]
  | i+1 => red :: blue :: forward i

theorem Step.prepend (L : Word) (s : Step x y) : Step (L ++ x) (L ++ y) := by
  cases s with
  | replace P Q a b =>
    simpa only [List.append_assoc] using Step.replace (L ++ P) Q a b

theorem Run.prepend (L : Word) (r : Run h x y) : Run h (L ++ x) (L ++ y) := by
  induction r with
  | nil => exact .nil _
  | cons s _ ih => exact .cons (s.prepend L) ih

/-- After n prescribed forward merges exactly h requests remain waiting. -/
theorem forward_run (n h : Nat) :
    Run n (initial (n+h)) (forward n ++ List.replicate h waiting) := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_add, initial, List.replicate_succ]
    exact .cons (Step.replace [] (List.replicate (n+h) waiting) true true)
      (ih.prepend [red, blue])

/-- The order just proved necessary is attained by always replacing
the head together with its right neighbor in the forward orientation. -/
theorem realize (h : Nat) :
    Run h (initial h) (forward h) ∧ (forward h).map finish = alternating h := by
  have r : Run h (initial h) (forward h) := by simpa using forward_run h 0
  exact ⟨r, alternating_of_run (.refl _) r⟩

end DSA.Hardness.Head
