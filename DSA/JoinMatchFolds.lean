/-
Copyright (c) 2026 Klaus Jansen and Tobias Mömke.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DSA.JoinMatchTime
public import DSA.JoinMatchLengths

@[expose] public section

/-!
# Polynomial time of the matching algorithm

The forward pass uses a stack of instructions. Its output size
and every intermediate list of the reverse pass are bounded
using the input label lengths, also for malformed inputs.
-/

namespace DSA.Join.Matchings.Code
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} [DecidableEq α] (enc : α ↪ List Bool)

abbrev Object (α : Type) := Pairs α × Pairs α
abbrev objectCode := encProd (pairsCode enc) (pairsCode enc)

def short (n : ℕ) (a : α) := (enc a).length ≤ n

def pairsBudget (n : ℕ) := 2*n*(2*(3*n+1)+1)
def editsBudget (n : ℕ) := n*(2*(9*n+4)+1)

theorem pairs_poly {β : Type} (f : β → ℕ) : PolyBounded f (pairsBudget ∘ f) := by
  have h : PolyBounded f f := PolyBounded.self
  exact ((PolyBounded.const 2).mul h).mul
    (((PolyBounded.const 2).mul (((PolyBounded.const 3).mul h).add
      (PolyBounded.const 1))).add (PolyBounded.const 1))

theorem edits_poly {β : Type} (f : β → ℕ) : PolyBounded f (editsBudget ∘ f) := by
  have h : PolyBounded f f := PolyBounded.self
  exact h.mul (((PolyBounded.const 2).mul (((PolyBounded.const 9).mul h).add
    (PolyBounded.const 4))).add (PolyBounded.const 1))

variable {n : ℕ} {P : Pairs α} {xs : List (Edit α)}

omit [DecidableEq α] in
theorem pairs_cost (hl : P.length ≤ 2*n) (h : All (short enc n) P) :
    (pairsCode enc P).length ≤ pairsBudget n := by
  apply length_encList_le_mul (edgeCode enc) hl
  intro e he
  obtain ⟨hl,hr⟩ := h e he
  unfold short at hl hr
  rw [edgeCode,length_encProd]
  omega

omit [DecidableEq α] in
theorem edits_cost (hl : xs.length ≤ n) (h : ∀ v ∈ xs, Valid (short enc n) v) :
    (editsCode enc xs).length ≤ editsBudget n := by
  apply length_encList_le_mul (editCode enc) hl
  intro v hv
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := h v hv
  unfold short at ha hb hc hd
  rw [editCode,edgeCode,length_encProd,length_encProd,length_encProd]
  omega

omit [DecidableEq α] in
theorem pairs_small (h : (pairsCode enc P).length ≤ n) :
    P.length ≤ n ∧ All (short enc n) P := by
  refine ⟨(Cslib.Encoding.length_le_length_encList _ _).trans h,?_⟩
  intro e he
  have hh := (length_le_encList_of_mem (edgeCode enc) he).trans h
  rw [edgeCode,length_encProd] at hh
  unfold Good short
  omega

omit [DecidableEq α] in
theorem edits_small (h : (editsCode enc xs).length ≤ n) :
    xs.length ≤ n ∧ ∀ v ∈ xs, Valid (short enc n) v := by
  refine ⟨(Cslib.Encoding.length_le_length_encList _ _).trans h,?_⟩
  intro e he
  have hh := (length_le_encList_of_mem (editCode enc) he).trans h
  rw [editCode,edgeCode,length_encProd,length_encProd,length_encProd] at hh
  unfold Valid Good short
  omega

def forward (p : Object α) := p.2.foldl step (p.1,[])

def back (xs : List (Edit α)) := xs.foldl write []

def sourceSize (p : Object α) := (objectCode enc p).length

def forwardInv (p : Object α) (done : Pairs α) (v : Work α) :=
  v.1.length ≤ p.1.length + done.length ∧ v.2.length = done.length ∧
  All (short enc (sourceSize enc p)) v.1 ∧ ∀ e ∈ v.2, Valid (short enc (sourceSize enc p)) e

omit [DecidableEq α] in
theorem initial_small (p : Object α) :
    (pairsCode enc p.1).length ≤ sourceSize enc p ∧ (pairsCode enc p.2).length ≤ sourceSize enc p := by
  unfold sourceSize objectCode
  rw [length_encProd]
  omega

theorem forward_time : ComputableInPolyTime forward (objectCode enc) (workCode enc) := by
  have hp := id' (encIn := objectCode enc)
  have hc := (((PolyBounded.const 2).mul (pairs_poly (sourceSize enc))).add
    (PolyBounded.const 1)).add (edits_poly (sourceSize enc))
  refine (foldl_spec (step := step) hp.snd' (hp.fst'.prod (const [])) (step_time enc)
    (forwardInv enc) ?_ ?_ hc ?_).1
  · intro p
    exact ⟨le_rfl,rfl,(pairs_small enc (initial_small enc p).1).2,by simp⟩
  · intro p done v e hp h
    obtain ⟨hl,hm,hu,hv⟩ := h
    have he := (pairs_small enc (initial_small enc p).2).2 e
      (hp.subset (by simp))
    refine ⟨?_,?_,advance_good hu he,?_⟩
    · simp only [step,List.length_append,List.length_singleton]
      have := advance_length v.1 e
      omega
    · simp [step,hm]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact instruction_good hu he
      · exact hv _ ha
  · intro p done v hp h
    obtain ⟨hl,hm,hu,hv⟩ := h
    have hx := (pairs_small enc (initial_small enc p).1).1
    have hy := hp.length_le.trans (pairs_small enc (initial_small enc p).2).1
    rw [length_encProd]
    exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (pairs_cost enc (by omega) hu)) _)
      (edits_cost enc (hm.le.trans hy) hv)

theorem back_time : ComputableInPolyTime back (editsCode enc) (pairsCode enc) := by
  let size := fun xs => (editsCode enc xs).length
  let inv := fun xs (done : List (Edit α)) (P : Pairs α) =>
    P.length ≤ 2*done.length ∧ All (short enc (size xs)) P
  refine (foldl_spec (step := write) id' (const []) (write_time enc) inv
    (by intro; simp [inv,All]) ?_ (pairs_poly size) ?_).1
  · intro xs done P v hp h
    have hv := (edits_small enc (xs := xs) le_rfl).2 v
      (hp.subset (by simp))
    refine ⟨?_,write_good h.2 hv⟩
    have := write_length P v
    have := h.1
    simp only [List.length_append,List.length_singleton]
    omega
  · intro xs done P hp h
    exact pairs_cost enc (h.1.trans (Nat.mul_le_mul_left 2
      (hp.length_le.trans (edits_small enc le_rfl).1))) h.2

theorem contract_time : ComputableInPolyTime
    (fun p : Object α => contract p.1 p.2) (objectCode enc) (pairsCode enc) := by
  apply ((back_time enc).comp (forward_time enc).snd').of_enc_eq
  intro p
  simp [forward,back,run_eq]

end DSA.Join.Matchings.Code
